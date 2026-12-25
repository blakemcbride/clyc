#!/usr/bin/env python3
# Normalizes the output of JavaExamplesRunner for comparison: ids and
# addresses go, and the events of the asynchronous example are reduced to
# the order of the event kinds with the inference status at each (the server
# delivers answers in batches that depend on timing), then the final answers.
import sys, re
out = []; event = None; status = None; answers = []
def flush():
    global event, status, answers
    if event:
        line = "EVENT %s %s" % (event, status)
        if event == "NEW ANSWERS": line = "EVENT NEW ANSWERS"
        # answers come in batches whose number and place depend on timing:
        # only the first batch is recorded
        if line == "EVENT NEW ANSWERS" and line in out: line = None
        if line and (not out or out[-1] != line): out.append(line)
        if event == "TERMINATED": out.extend(sorted(answers))
    event = None; status = None; answers = []
for l in sys.stdin:
    l = l.rstrip("\n")
    m = re.match(r"E GOT (.*) EVENT", l)
    if m: flush(); event = m.group(1); continue
    if event:
        if l.startswith("E  Status: :"): status = l[11:]; continue
        if l.startswith("E  (("): answers.append("  " + l[3:]); continue
        if l.startswith("E  ") or l.startswith("E (") or l.startswith("E   "): continue
        flush()
    if re.match(r"E  (Id|Server|ProblemStore id|Inference id)", l): continue
    m = re.match(r"(E Got (?:instances|generalizations|specializations) of \w+: )\((.*)\)$", l)
    if m:  # a list of terms: compared in any order
        depth = 0; items = []; cur = ""
        for ch in m.group(2):
            if ch == "(": depth += 1
            if ch == ")": depth -= 1
            if ch == " " and depth == 0: items.append(cur); cur = ""
            else: cur += ch
        if cur: items.append(cur)
        l = m.group(1) + " ".join(sorted(items))
    out.append(l)
flush()
print("\n".join(out))
