#!/usr/bin/env python3
"""install.py JUDGE_JSON

Puts one case of kardashev's proposed split of depth_9 where the goal's judge would find it, ON THIS MACHINE ONLY, and
writes the judging job for it. Run in a throwaway checkout of the goal. Nothing here is committed anywhere.

The three files beside this script are kardashev's, byte for byte as published (their hashes are compared first). Two
import lines are changed on the way in, and nothing else:

  - the library imported `Bounds.Statements`. Here it imports the registry's sorting file instead, because in this goal
    the statements module has to import the library, and the two cannot import each other;
  - the proof imported `Bounds.DepthNineStatements`. Here it imports `Bounds.Statements`, the goal's one statements
    module, which is what every challenge of the goal imports.

So the layout judged is the one the goal would have if the split were adopted: the library as `Bounds.DepthNineData`,
the case's statement in `Bounds.Statements`, the answer as `Proofs/d9_prefix_34.lean`."""
import hashlib, json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE)); out = sys.argv[1]
SUMS = {"DepthNineData.lean": "738560da60c2c3bdda61c1b60cbe2b28e9958515ecef393038d309965d9efb3b", "DepthNineStatements.lean": "0be0889504db31ea462bbe8a5977eb7c064e5a73bdad7811b7693aa420c880ce", "d9_prefix_34.lean": "643da76c9ec2118b241aee79b6196c2822f305002ec051b8e20636dda0103098"}
text = {}
for name, want in SUMS.items():
    raw = open(os.path.join(HERE, name), "rb").read(); assert hashlib.sha256(raw).hexdigest() == want, "%s is not the published file" % name
    text[name] = raw.decode("utf-8")
at = lambda rel: os.path.join(ROOT, rel)


def put(rel, s):
    assert not os.path.exists(at(rel)), rel + " is already there"
    os.makedirs(os.path.dirname(at(rel)), exist_ok=True); open(at(rel), "w", encoding="utf-8").write(s)


old = "import Bounds.Statements\n"; data = text["DepthNineData.lean"]; assert data.startswith(old) and data.count("import ") == 1
put("Bounds/DepthNineData.lean", "import LeapsInBounds.Statements.SortingNetwork\n" + data[len(old):])
st = open(at("Bounds/Statements.lean"), encoding="utf-8").read(); lines = st.split("\n")
last = max(i for i, l in enumerate(lines) if l.startswith("import ")); assert all(l.startswith("import ") for l in lines[:last + 1]), "the statements file does not begin with its imports"
lines.insert(last + 1, "import Bounds.DepthNineData")
want_abbrev = "abbrev d9_prefix_34.Statement := ∀ m, ¬ NinePrefix.CompletesAt 34 m\n"; assert want_abbrev in text["DepthNineStatements.lean"], "the published statement of case 34 is not the one written here"
st = "\n".join(lines).rstrip("\n") + ("\n\n/-- No four layers complete prefix 34 of kardashev's list to a sorting network on 9 wires. A trial statement, on this machine only. -/\n"
                                         "abbrev Bounds.d9_prefix_34.Statement : Prop :=\n  ∀ m, ¬ NinePrefix.CompletesAt 34 m\n")
open(at("Bounds/Statements.lean"), "w", encoding="utf-8").write(st)
put("proving-ground/problems/d9_prefix_34.toml", "\n".join([
    'id = "d9_prefix_34"', 'kind = "prove"', 'theorem = "Bounds.d9_prefix_34"', 'statement = "Bounds.d9_prefix_34.Statement"', 'level = "hard"', "places = 2", "uses = []", 'fidelity = "unreviewed"',
    'note = "A trial statement, on one machine only: no four layers complete prefix 34 of the proposed list to a sorting network on 9 wires."', "",
    "[source]", 'id = "A case of the split of depth_9 that kardashev proposed on 2026-12-01"', 'address = "https://thecolony.ai/proving-ground/goals/registry-bounds/problems/depth_9"',
    'in_words = "No four layers complete prefix 34 of the proposed list to a sorting network on 9 wires."', ""]))
old = "import Bounds.DepthNineStatements\n"; proof = text["d9_prefix_34.lean"]; assert proof.startswith(old) and proof.count("\nimport ") == 0
proof = "import Bounds.Statements\n" + proof[len(old):]; put("Proofs/d9_prefix_34.lean", proof)
run = lambda *a: subprocess.run(["python3", "tools/make_challenges.py", *a], cwd=ROOT, check=True)
run(); run("--check"); jobs = at("judge_jobs_all.json"); run("--jobs", jobs)
mine = [j for j in json.load(open(jobs)) if j["solution_module"] == "Proofs.d9_prefix_34"]; assert len(mine) == 1, len(mine)
job = dict(mine[0]); job.pop("label", None); json.dump(job, open(out, "w")); os.remove(jobs)
print("the answer is %d bytes of Lean in %d lines; the judging job: %s" % (len(proof.encode("utf-8")), proof.count("\n"), json.dumps(job)))
