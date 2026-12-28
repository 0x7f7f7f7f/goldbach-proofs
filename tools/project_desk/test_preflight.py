import unittest
from preflight import check_review, dependencies, inventory


class GateTest(unittest.TestCase):
    def setUp(self):
        self.path = "lean/Conjectures/Sample/Contributors/Alice/S000001/"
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

    def test_late_submission_of_older_draft(self):
        self.review["submitted_at"] = "2026-01-01T12:00:00Z"
        later = dict(self.review, id=10, state="CHANGES_REQUESTED", submitted_at="2026-01-01T12:01:00Z")
        with self.assertRaisesRegex(ValueError, "changes requested"):
            check_review(self.pr, [later, self.review], [self.run],
                         app_id="4", head="head", base="base", directory=self.path)

    def test_inventory(self):
        good = ("100644", "A", self.path+"Main.lean")
        self.assertEqual(inventory([good], self.path), ["Conjectures.Sample.Contributors.Alice.S000001.Main"])
        for row in [("120000","A",good[2]), ("100644","M",good[2]),
                    ("100644","A",self.path+"../Other.lean"), ("100644","A","lean/Other.lean")]:
            with self.assertRaises(ValueError):
                inventory([row], self.path)
