package export

import (
	"strings"
	"testing"
)

func TestParseReportsLine(t *testing.T) {
	input := `{"in":1,"str":{"pre":0,"str":"x"}}
{"ie":0,"sort":0}
{"ie":1,"app":{"fn":0,"arg":7}}
`
	_, err := Parse(strings.NewReader(input))
	if err == nil || !strings.Contains(err.Error(), "line 3: unknown expression index 7") {
		t.Fatalf("got error %v", err)
	}
}
