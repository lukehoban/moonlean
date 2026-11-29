// Fast two-pass closure & proof-slice extractor for lean4export 3.x NDJSON.
// Usage:
//   extract_spine <input.ndjson.zst> --roots r1,r2,... [--proof-prefixes p1,p2,...] > out.ndjson
//
// Keeps every declaration that the roots' types (and definition values) mention,
// transitively. Any theorem whose full name equals a prefix in --proof-prefixes
// or starts with `<prefix>.` keeps its real `thm` proof value (so its auxiliary
// `_proof_` and `_simp_` lemmas are kept and checked too). All other theorems
// reached in the closure have their proof values omitted and are emitted as
// axioms listed in `meta.moonlean.trusted`.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdbool.h>

static void die(const char *msg) {
    fprintf(stderr, "extract_spine: %s\n", msg);
    exit(1);
}

typedef struct {
    int32_t pre;
    uint32_t off;
    uint16_t len;
} NameEntry;

typedef struct {
    int32_t k0, k1, k2;
    int32_t econst;
    int32_t ename;
} ExprEntry;

typedef struct {
    int32_t *consts; int nconsts;
    int32_t *mnames; int nmnames;
    int32_t *ty;     int nty;
    int32_t *val;    int nval;
    int32_t main_name;
    int32_t lps_off, lps_len;
    int32_t type_id;
    bool is_thm;
} DeclEntry;

static NameEntry *names = NULL; size_t cap_names = 0, max_name = 0;
static char *str_pool = NULL; size_t len_pool = 0, cap_pool = 0;
static ExprEntry *exprs = NULL; size_t cap_exprs = 0, max_expr = 0;
static DeclEntry *decls = NULL; size_t len_decls = 0, cap_decls = 0;
static int32_t *by_name = NULL;
static uint8_t *level_names = NULL;

static uint32_t pool_add(const char *s, size_t n) {
    if (len_pool + n + 1 > cap_pool) {
        cap_pool = cap_pool ? cap_pool * 2 : (1 << 22);
        while (cap_pool < len_pool + n + 1) cap_pool *= 2;
        str_pool = realloc(str_pool, cap_pool);
    }
    uint32_t off = (uint32_t)len_pool;
    memcpy(str_pool + off, s, n);
    str_pool[off + n] = 0;
    len_pool += n + 1;
    return off;
}

static void ensure_name(size_t id) {
    if (id >= cap_names) {
        size_t nc = cap_names ? cap_names * 2 : (1 << 20);
        while (nc <= id) nc *= 2;
        names = realloc(names, nc * sizeof(NameEntry));
        memset(names + cap_names, 0, (nc - cap_names) * sizeof(NameEntry));
        level_names = realloc(level_names, nc);
        memset(level_names + cap_names, 0, nc - cap_names);
        cap_names = nc;
    }
    if (id > max_name) max_name = id;
}

static void ensure_expr(size_t id) {
    if (id >= cap_exprs) {
        size_t nc = cap_exprs ? cap_exprs * 2 : (1 << 22);
        while (nc <= id) nc *= 2;
        exprs = realloc(exprs, nc * sizeof(ExprEntry));
        for (size_t i = cap_exprs; i < nc; i++) {
            exprs[i] = (ExprEntry){-1, -1, -1, -1, -1};
        }
        cap_exprs = nc;
    }
    if (id > max_expr) max_expr = id;
}

static int32_t parse_int_after(const char *line, const char *key) {
    const char *p = strstr(line, key);
    if (!p) return -1;
    p += strlen(key);
    while (*p == ' ') p++;
    return (int32_t)strtol(p, NULL, 10);
}

static void parse_int_array_after(const char *p, int32_t **arr, int *n, int *cap) {
    while (*p && *p != '[') p++;
    if (*p != '[') return;
    p++;
    while (*p && *p != ']') {
        if ((*p >= '0' && *p <= '9') || *p == '-') {
            char *end;
            int32_t v = (int32_t)strtol(p, &end, 10);
            if (*n >= *cap) {
                *cap = *cap ? *cap * 2 : 8;
                *arr = realloc(*arr, (*cap) * sizeof(int32_t));
            }
            (*arr)[(*n)++] = v;
            p = end;
        } else {
            p++;
        }
    }
}

static void push_i32(int32_t **arr, int *n, int *cap, int32_t v) {
    if (v < 0) return;
    if (*n >= *cap) {
        *cap = *cap ? *cap * 2 : 8;
        *arr = realloc(*arr, (*cap) * sizeof(int32_t));
    }
    (*arr)[(*n)++] = v;
}

static void parse_all_occurrences(const char *line, const char *key, int32_t **arr, int *n, int *cap, bool is_array) {
    const char *p = line;
    size_t klen = strlen(key);
    while ((p = strstr(p, key)) != NULL) {
        p += klen;
        if (is_array) {
            parse_int_array_after(p, arr, n, cap);
        } else {
            int32_t v = (int32_t)strtol(p, NULL, 10);
            push_i32(arr, n, cap, v);
        }
    }
}

static size_t format_name(int32_t id, char *buf, size_t bufsz) {
    int32_t stack[256];
    int sp = 0;
    while (id > 0 && (size_t)id <= max_name && sp < 256) {
        stack[sp++] = id;
        id = names[id].pre;
    }
    size_t pos = 0;
    for (int i = sp - 1; i >= 0; i--) {
        if (i < sp - 1 && pos + 1 < bufsz) buf[pos++] = '.';
        uint16_t l = names[stack[i]].len;
        if (pos + l >= bufsz) l = (uint16_t)(bufsz - 1 - pos);
        memcpy(buf + pos, str_pool + names[stack[i]].off, l);
        pos += l;
    }
    buf[pos] = 0;
    return pos;
}

static bool matches_prefix(const char *full, char **prefixes, int nprefixes) {
    for (int i = 0; i < nprefixes; i++) {
        size_t plen = strlen(prefixes[i]);
        if (strncmp(full, prefixes[i], plen) == 0 && (full[plen] == 0 || full[plen] == '.')) {
            return true;
        }
    }
    return false;
}

static FILE *open_zst(const char *path) {
    char cmd[2048];
    snprintf(cmd, sizeof(cmd), "zstd -dc '%s'", path);
    FILE *fp = popen(cmd, "r");
    if (!fp) die("popen failed");
    return fp;
}

static const char *KERNEL_EXTRAS[] = {
    "Nat", "Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.gcd", "Nat.beq",
    "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight", "Nat.pow",
    "Nat.log2", "String", "String.ofList", "Char.ofNat", "Eq", "Bool", NULL
};

int main(int argc, char **argv) {
    if (argc < 2) die("usage: extract_spine <input.zst> [--roots a,b] [--proof-prefixes p,q]");
    const char *input_path = argv[1];
    char *roots[128]; int nroots = 0;
    char *prefixes[128]; int nprefixes = 0;
    bool all_proofs = false;

    for (int i = 2; i < argc; i++) {
        if (strcmp(argv[i], "--all-proofs") == 0) {
            all_proofs = true;
        } else if (strcmp(argv[i], "--roots") == 0 && i + 1 < argc) {
            char *s = strdup(argv[++i]);
            for (char *tok = strtok(s, ","); tok; tok = strtok(NULL, ",")) roots[nroots++] = tok;
        } else if (strcmp(argv[i], "--proof-prefixes") == 0 && i + 1 < argc) {
            char *s = strdup(argv[++i]);
            for (char *tok = strtok(s, ","); tok; tok = strtok(NULL, ",")) prefixes[nprefixes++] = tok;
        }
    }

    ensure_name(0);
    ensure_expr(0);

    FILE *fp = open_zst(input_path);
    char *line = NULL;
    size_t line_cap = 0;
    ssize_t line_len;

    while ((line_len = getline(&line, &line_cap, fp)) > 0) {
        if (strncmp(line, "{\"in\":", 6) == 0) {
            int32_t id = (int32_t)strtol(line + 6, NULL, 10);
            ensure_name((size_t)id);
            int32_t pre = parse_int_after(line, "\"pre\":");
            const char *sp = strstr(line, "\"str\":\"");
            if (sp) {
                sp += 7;
                char tmp[4096]; size_t ti = 0;
                while (*sp && *sp != '"' && ti + 1 < sizeof(tmp)) {
                    if (*sp == '\\' && sp[1]) { sp++; tmp[ti++] = *sp++; }
                    else tmp[ti++] = *sp++;
                }
                names[id] = (NameEntry){pre, pool_add(tmp, ti), (uint16_t)ti};
            } else {
                int32_t num = parse_int_after(line, "\"i\":");
                char tmp[64];
                int ti = snprintf(tmp, sizeof(tmp), "%d", num);
                names[id] = (NameEntry){pre, pool_add(tmp, (size_t)ti), (uint16_t)ti};
            }
        } else if (strncmp(line, "{\"il\":", 6) == 0) {
            int32_t p = parse_int_after(line, "\"param\":");
            if (p >= 0) { ensure_name((size_t)p); level_names[p] = 1; }
        } else if (strncmp(line, "{\"meta\":", 8) == 0) {
            continue;
        } else if (strncmp(line, "{\"def\":", 7) == 0 ||
                   strncmp(line, "{\"thm\":", 7) == 0 ||
                   strncmp(line, "{\"axiom\":", 9) == 0 ||
                   strncmp(line, "{\"opaque\":", 10) == 0 ||
                   strncmp(line, "{\"quot\":", 8) == 0 ||
                   strncmp(line, "{\"inductive\":", 13) == 0) {
            if (len_decls >= cap_decls) {
                cap_decls = cap_decls ? cap_decls * 2 : (1 << 18);
                decls = realloc(decls, cap_decls * sizeof(DeclEntry));
            }
            DeclEntry d = {0};
            int cc = 0, cm = 0, ct = 0, cv = 0;
            if (strncmp(line, "{\"inductive\":", 13) == 0) {
                parse_all_occurrences(line, "\"name\":", &d.consts, &d.nconsts, &cc, false);
                for (int j = 0; j < d.nconsts; j++) push_i32(&d.mnames, &d.nmnames, &cm, d.consts[j]);
                parse_all_occurrences(line, "\"levelParams\":", &d.mnames, &d.nmnames, &cm, true);
                parse_all_occurrences(line, "\"all\":", &d.mnames, &d.nmnames, &cm, true);
                parse_all_occurrences(line, "\"ctors\":[", &d.mnames, &d.nmnames, &cm, true);
                parse_all_occurrences(line, "\"ctor\":", &d.mnames, &d.nmnames, &cm, false);
                parse_all_occurrences(line, "\"induct\":", &d.mnames, &d.nmnames, &cm, false);
                parse_all_occurrences(line, "\"type\":", &d.ty, &d.nty, &ct, false);
                parse_all_occurrences(line, "\"rhs\":", &d.ty, &d.nty, &ct, false);
                d.main_name = d.nconsts ? d.consts[0] : -1;
            } else {
                d.is_thm = (strncmp(line, "{\"thm\":", 7) == 0);
                int32_t nm = parse_int_after(line, "\"name\":");
                d.main_name = nm;
                push_i32(&d.consts, &d.nconsts, &cc, nm);
                push_i32(&d.mnames, &d.nmnames, &cm, nm);
                const char *lp = strstr(line, "\"levelParams\":");
                if (lp) {
                    parse_int_array_after(lp + 14, &d.mnames, &d.nmnames, &cm);
                    const char *lb = strchr(lp + 14, '[');
                    const char *rb = lb ? strchr(lb, ']') : NULL;
                    if (lb && rb) {
                        d.lps_off = (int32_t)pool_add(lb, (size_t)(rb - lb + 1));
                        d.lps_len = (int32_t)(rb - lb + 1);
                    }
                }
                const char *al = strstr(line, "\"all\":");
                if (al) parse_int_array_after(al + 6, &d.mnames, &d.nmnames, &cm);
                int32_t ty = parse_int_after(line, "\"type\":");
                d.type_id = ty;
                push_i32(&d.ty, &d.nty, &ct, ty);
                int32_t val = parse_int_after(line, "\"value\":");
                push_i32(&d.val, &d.nval, &cv, val);
            }
            decls[len_decls++] = d;
        } else {
            int32_t ie = parse_int_after(line, "\"ie\":");
            if (ie < 0) continue;
            ensure_expr((size_t)ie);
            if (strncmp(line, "{\"app\":", 7) == 0) {
                exprs[ie].k0 = parse_int_after(line, "\"fn\":");
                exprs[ie].k1 = parse_int_after(line, "\"arg\":");
            } else if (strncmp(line, "{\"const\":", 9) == 0) {
                exprs[ie].econst = parse_int_after(line, "\"name\":");
            } else if (strncmp(line, "{\"forallE\":", 11) == 0 || strstr(line, "\"lam\":{")) {
                exprs[ie].k0 = parse_int_after(line, "\"type\":");
                exprs[ie].k1 = parse_int_after(line, "\"body\":");
                exprs[ie].ename = parse_int_after(line, "\"name\":");
            } else if (strstr(line, "\"letE\":{")) {
                exprs[ie].k0 = parse_int_after(line, "\"type\":");
                exprs[ie].k1 = parse_int_after(line, "\"value\":");
                exprs[ie].k2 = parse_int_after(line, "\"body\":");
                exprs[ie].ename = parse_int_after(line, "\"name\":");
            } else if (strstr(line, "\"proj\":{")) {
                exprs[ie].k0 = parse_int_after(line, "\"struct\":");
                exprs[ie].ename = parse_int_after(line, "\"typeName\":");
            } else if (strstr(line, "\"mdata\":{")) {
                exprs[ie].k0 = parse_int_after(line, "\"expr\":");
            }
        }
    }
    pclose(fp);

    by_name = malloc((max_name + 1) * sizeof(int32_t));
    for (size_t i = 0; i <= max_name; i++) by_name[i] = -1;
    for (size_t d = 0; d < len_decls; d++) {
        for (int j = 0; j < decls[d].nconsts; j++) {
            int32_t c = decls[d].consts[j];
            if (c >= 0 && (size_t)c <= max_name) by_name[c] = (int32_t)d;
        }
    }

    int32_t *want = malloc((len_decls + 128) * sizeof(int32_t));
    int nwant = 0;
    char nbuf[4096];

    for (size_t id = 1; id <= max_name; id++) {
        if (by_name[id] < 0) continue;
        format_name((int32_t)id, nbuf, sizeof(nbuf));
        for (int r = 0; r < nroots; r++) {
            if (strcmp(nbuf, roots[r]) == 0) want[nwant++] = by_name[id];
        }
        for (int k = 0; KERNEL_EXTRAS[k]; k++) {
            if (strcmp(nbuf, KERNEL_EXTRAS[k]) == 0) want[nwant++] = by_name[id];
        }
    }

    uint8_t *keep_decl = calloc(len_decls, 1);
    uint8_t *trusted_decl = calloc(len_decls, 1);
    uint8_t *proved_thm = calloc(len_decls, 1);
    uint8_t *seen_expr = calloc(max_expr + 1, 1);
    int32_t *estack = malloc((max_expr + 16) * sizeof(int32_t));
    int esp = 0;

    while (nwant > 0) {
        int32_t d = want[--nwant];
        if (keep_decl[d]) continue;
        keep_decl[d] = 1;
        for (int j = 0; j < decls[d].nty; j++) estack[esp++] = decls[d].ty[j];
        if (decls[d].is_thm) {
            format_name(decls[d].main_name, nbuf, sizeof(nbuf));
            if (all_proofs || matches_prefix(nbuf, prefixes, nprefixes)) {
                proved_thm[d] = 1;
                for (int j = 0; j < decls[d].nval; j++) estack[esp++] = decls[d].val[j];
            } else {
                trusted_decl[d] = 1;
            }
        } else {
            for (int j = 0; j < decls[d].nval; j++) estack[esp++] = decls[d].val[j];
        }

        while (esp > 0) {
            int32_t e = estack[--esp];
            if (e < 0 || (size_t)e > max_expr || seen_expr[e]) continue;
            seen_expr[e] = 1;
            int32_t c = exprs[e].econst;
            if (c >= 0) {
                if ((size_t)c <= max_name && by_name[c] >= 0 && !keep_decl[by_name[c]]) {
                    want[nwant++] = by_name[c];
                }
                continue;
            }
            if (exprs[e].k0 >= 0 && !seen_expr[exprs[e].k0]) estack[esp++] = exprs[e].k0;
            if (exprs[e].k1 >= 0 && !seen_expr[exprs[e].k1]) estack[esp++] = exprs[e].k1;
            if (exprs[e].k2 >= 0 && !seen_expr[exprs[e].k2]) estack[esp++] = exprs[e].k2;
        }
    }

    uint8_t *keep_name = calloc(max_name + 1, 1);
    for (size_t i = 1; i <= max_name; i++) if (level_names[i]) keep_name[i] = 1;
    for (size_t e = 0; e <= max_expr; e++) {
        if (!seen_expr[e]) continue;
        if (exprs[e].econst >= 0) keep_name[exprs[e].econst] = 1;
        if (exprs[e].ename >= 0) keep_name[exprs[e].ename] = 1;
    }
    for (size_t d = 0; d < len_decls; d++) {
        if (!keep_decl[d]) continue;
        for (int j = 0; j < decls[d].nmnames; j++) {
            int32_t nm = decls[d].mnames[j];
            if (nm >= 0 && (size_t)nm <= max_name) keep_name[nm] = 1;
        }
    }
    for (size_t i = max_name; i >= 1; i--) {
        if (keep_name[i]) {
            int32_t p = names[i].pre;
            while (p > 0 && (size_t)p <= max_name) {
                keep_name[p] = 1;
                p = names[p].pre;
            }
        }
    }

    fp = open_zst(input_path);
    size_t decl_idx = 0;
    size_t kept_count = 0, trusted_count = 0, proved_count = 0, bytes_out = 0;
    for (size_t d = 0; d < len_decls; d++) {
        if (keep_decl[d]) kept_count++;
        if (trusted_decl[d]) trusted_count++;
        if (proved_thm[d]) proved_count++;
    }

    while ((line_len = getline(&line, &line_cap, fp)) > 0) {
        if (strncmp(line, "{\"in\":", 6) == 0) {
            int32_t id = (int32_t)strtol(line + 6, NULL, 10);
            if (id >= 0 && (size_t)id <= max_name && keep_name[id]) {
                fwrite(line, 1, (size_t)line_len, stdout);
                bytes_out += (size_t)line_len;
            }
        } else if (strncmp(line, "{\"il\":", 6) == 0) {
            fwrite(line, 1, (size_t)line_len, stdout);
            bytes_out += (size_t)line_len;
        } else if (strncmp(line, "{\"meta\":", 8) == 0) {
            size_t end = (size_t)line_len;
            while (end > 0 && (line[end - 1] == '\n' || line[end - 1] == '\r')) end--;
            fwrite(line, 1, end - 2, stdout);
            printf(",\"moonlean\":{\"roots\":[");
            for (int r = 0; r < nroots; r++) printf("%s\"%s\"", r ? "," : "", roots[r]);
            printf("],\"proved\":[");
            bool first = true;
            for (size_t d = 0; d < len_decls; d++) {
                if (!proved_thm[d]) continue;
                format_name(decls[d].main_name, nbuf, sizeof(nbuf));
                printf("%s\"%s\"", first ? "" : ",", nbuf);
                first = false;
            }
            printf("],\"trusted\":[");
            first = true;
            for (size_t d = 0; d < len_decls; d++) {
                if (!trusted_decl[d]) continue;
                format_name(decls[d].main_name, nbuf, sizeof(nbuf));
                printf("%s\"%s\"", first ? "" : ",", nbuf);
                first = false;
            }
            printf("]}}}\n");
        } else if (strncmp(line, "{\"def\":", 7) == 0 ||
                   strncmp(line, "{\"thm\":", 7) == 0 ||
                   strncmp(line, "{\"axiom\":", 9) == 0 ||
                   strncmp(line, "{\"opaque\":", 10) == 0 ||
                   strncmp(line, "{\"quot\":", 8) == 0 ||
                   strncmp(line, "{\"inductive\":", 13) == 0) {
            size_t d = decl_idx++;
            if (keep_decl[d]) {
                if (trusted_decl[d]) {
                    const char *lps = decls[d].lps_len ? (str_pool + decls[d].lps_off) : "[]";
                    int n = printf("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":%.*s,\"name\":%d,\"type\":%d}}\n",
                                   decls[d].lps_len ? decls[d].lps_len : 2, lps,
                                   decls[d].main_name, decls[d].type_id);
                    bytes_out += (size_t)n;
                } else {
                    fwrite(line, 1, (size_t)line_len, stdout);
                    bytes_out += (size_t)line_len;
                }
            }
        } else {
            int32_t ie = parse_int_after(line, "\"ie\":");
            if (ie >= 0 && (size_t)ie <= max_expr && seen_expr[ie]) {
                fwrite(line, 1, (size_t)line_len, stdout);
                bytes_out += (size_t)line_len;
            }
        }
    }
    pclose(fp);
    fprintf(stderr, "extract_spine: kept %zu/%zu decls (%zu proved thms, %zu trusted thm-axioms), %zu bytes\n",
            kept_count, len_decls, proved_count, trusted_count, bytes_out);
    return 0;
}
