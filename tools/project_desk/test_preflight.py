import unittest
from preflight import check_review, check_unused, dependencies, inventory


class GateTest(unittest.TestCase):
    def setUp(self):
        self.path = "lean/Conjectures/Sample/GlobalFunctionField/"
        self.pr = dict(number=8, base=dict(sha="base", ref="main"), head=dict(sha="head"),
                       draft=False, state="open", user=dict(id=1))
        self.review = dict(id=11, user=dict(id=2), state="APPROVED", commit_id="head")
        self.run = dict(id=1, app=dict(id=4), name="Project / Peer review", head_sha="head", conclusion="success",
                        external_id='{"pr":8,"reviewer":2,"review":11,"directory":"'+self.path+'"}')

    def gate(self):
        check_review(self.pr, [self.review], [self.run], app_id="4", head="head", base="base", directory=self.path)

    def test_independent_latest(self):
        self.gate()
        for key, value in [("state", "DISMISSED"), ("user", {"id":1}), ("commit_id","old"),
                           ("state","CHANGES_REQUESTED")]:
            previous = self.review[key]
            self.review[key] = value
            with self.assertRaises(ValueError):
                self.gate()
            self.review[key] = previous
        self.run["app"]["id"] = 5
        with self.assertRaises(ValueError):
            self.gate()

    def test_transitive_imports(self):
        files = {"Conjectures.New": "import Mathlib\nimport Conjectures.Shared",
                 "Conjectures.Shared": "import Conjectures.Base -- trusted", "Conjectures.Base": ""}
        self.assertEqual(dependencies(["Conjectures.New"], files.__getitem__),
                         ["Conjectures.Base", "Conjectures.Shared"])

    def test_live_main_allows_new_announcements_and_unrelated_modules_only(self):
        before, after = "a"*40, "b"*40
        self.pr["base"]["sha"] = before
        item = dict(filename="lean/Conjectures/Another/Result.lean", status="added")
        diff = dict(status="ahead", total_commits=1, commits=[dict(sha=after)],
                    base_commit=dict(sha=before), merge_base_commit=dict(sha=before), files=[item])

        def gate(**changes):
            def read(path):
                if path == "git/ref/heads/main":
                    return dict(ref="refs/heads/main", object=dict(type="commit", sha=after))
                self.assertEqual(path, f"compare/{before}...{after}")
                return dict(diff, **changes)
            check_review(self.pr, [self.review], [self.run], app_id="4", head="head",
                         base=before, directory=self.path, read=read)

        gate()
        notice = dict(item, filename="research/projects/liuxiv/tasks/T000123.json")
        gate(files=[item, notice])
        with self.assertRaisesRegex(ValueError, "stale base"):
            gate(files=[dict(notice, status="modified")])
        for path in ("lean/Conjectures/Sample/New.lean", "lean/Conjectures/sample/Other.lean",
                     "lean/CheckLemma.lean", "lean/lean-toolchain", ".github/workflows/project-desk.yml"):
            with self.assertRaisesRegex(ValueError, "stale base"):
                gate(files=[item, dict(item, filename=path)])
        for changes in (dict(status="diverged"), dict(total_commits=2), dict(files=[item]*300),
                        dict(merge_base_commit=dict(sha="c"*40)), dict(commits=[dict(sha=before)]),
                        dict(files=[dict(item, status="modified")]), dict(files=[])):
            with self.assertRaisesRegex(ValueError, "stale base"):
                gate(**changes)
        self.review["state"] = "DISMISSED"
        with self.assertRaisesRegex(ValueError, "independent approval"):
            gate()

    def test_late_submission_of_older_draft(self):
        self.review["submitted_at"] = "2026-01-01T12:00:00Z"
        later = dict(self.review, id=10, state="CHANGES_REQUESTED", submitted_at="2026-01-01T12:01:00Z")
        with self.assertRaisesRegex(ValueError, "changes requested"):
            check_review(self.pr, [later, self.review], [self.run],
                         app_id="4", head="head", base="base", directory=self.path)

    def test_single_lean_file_and_name_guard(self):
        old = self.path
        self.path = old.rstrip("/")+".lean"
        with self.assertRaisesRegex(ValueError, "different PR or directory"):
            self.gate()
        self.run["external_id"] = self.run["external_id"].replace(old, self.path)
        self.gate()
        row = ("100644", "A", self.path)
        self.assertEqual(inventory([row], self.path), ["Conjectures.Sample.GlobalFunctionField"])
        for path in (old, self.path):
            check_unused(path, ["Other.lean", "OtherFolder"])
            for name in ("globalfunctionfield.lean", "GlobalFunctionField"):
                with self.assertRaisesRegex(ValueError, "already exists"):
                    check_unused(path, [name])
            with self.assertRaises(ValueError):
                inventory([row, ("100644", "A", old+"Basic.lean")], path)
        for suffix in ("S000001/", "Contributors/Alice/Field/", "User/Field.lean", "Proof42.lean",
                       "Test/", "Tmp.lean", "../Field.lean", "Field.lean/"):
            self.path = "lean/Conjectures/Sample/" + suffix
            with self.assertRaisesRegex(ValueError, "invalid submission root"):
                self.gate()

    def test_inventory(self):
        good = ("100644", "A", self.path+"Main.lean")
        self.assertEqual(inventory([good], self.path), ["Conjectures.Sample.GlobalFunctionField.Main"])
        for row in [("120000","A",good[2]), ("100644","M",good[2]),
                    ("100644","A",self.path+"../Other.lean"), ("100644","A","lean/Other.lean")]:
            with self.assertRaises(ValueError):
                inventory([row], self.path)
