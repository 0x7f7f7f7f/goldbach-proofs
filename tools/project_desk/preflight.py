"""Read-only preflight for the project runner. Never execute files from the PR here."""
import json
import os
import re
import subprocess
import sys
import urllib.request


def demand(value, message):
    if not value:
        raise ValueError(message)


def compatible_base(read, original, current, root):
    """Match the project gate and reconciler. Allow unrelated Lean additions and new task notices."""
    if original == current:
        return True
    if not all(re.fullmatch("[0-9a-f]{40}", sha) for sha in (original, current)):
        return False
    diff = read(f"compare/{original}...{current}")
    files, commits = diff.get("files") or [], diff.get("commits") or []
    # A compare response may omit files beyond 300 or commits beyond 250.
    if not (diff.get("status") == "ahead" and 0 < len(files) < 300 and
            diff.get("total_commits") == len(commits) < 250 and commits and
            diff["base_commit"]["sha"] == diff["merge_base_commit"]["sha"] == original and
            commits[-1]["sha"] == current):
        return False
    for change in files:
        path = change.get("filename", "")
        if change.get("status") != "added" or change.get("previous_filename"):
            return False
        if re.fullmatch(r"research/projects/[a-z0-9-]+/tasks/T[0-9]{6}\.json", path):
            continue
        if (not re.fullmatch(r"lean/Conjectures/[A-Za-z][A-Za-z0-9_]*/(?:[A-Za-z][A-Za-z0-9_]*/)*[A-Za-z][A-Za-z0-9_]*\.lean", path)
                or path.casefold().startswith(root.casefold() + "/")):
            return False
    return True


def valid_module(name):
    """Basic shape only. Independent review checks the mathematical meaning."""
    if not isinstance(name, str) or not re.fullmatch(r"[A-Z][A-Za-z0-9]{2,79}", name):
        return False
    return bool(re.search(r"[a-z].*[a-z]", name)) and not re.fullmatch(
        r"(?i)(?:test|temp|tmp|demo|example|foo|bar|baz|newfolder|folder|file|module|proof|"
        r"task|solution|submission|contributor[s]?|main|basic|untitled|placeholder|todo|aux|con|nul|prn)[0-9]*", name)


def target_parts(target):
    # The workflow's directory input is an exact .lean file or a slash-terminated folder.
    match = re.fullmatch(r"(lean/Conjectures/[A-Za-z][A-Za-z0-9_]*)/([A-Za-z0-9]+)(?:\.lean|/)", target)
    demand(match and valid_module(match[2]), "invalid submission root")
    return match[1], match[2]


def check_unused(target, names):
    _, module = target_parts(target)
    demand({module.casefold(), module.casefold()+".lean"}.isdisjoint(n.casefold() for n in names),
           "module already exists")


def check_review(pr, reviews, checks, *, app_id, head, base, directory, read=None):
    demand(pr["state"] == "open" and not pr["draft"], "PR must be open for review")
    demand(pr["base"]["ref"] == "main" and pr["head"]["sha"] == head, "stale head or target")
    root, _ = target_parts(directory)
    # A PR's base SHA may be the snapshot at opening, not the current main ref.
    current = pr["base"]["sha"]
    if read is not None:
        main = read("git/ref/heads/main")
        demand(main["ref"] == "refs/heads/main" and main["object"]["type"] == "commit", "missing main")
        current = main["object"]["sha"]
    if current != base:
        demand(read is not None and compatible_base(read, base, current, root), "stale base")
    latest = {}
    for review in sorted(reviews, key=lambda r: (r.get("submitted_at") or "", r["id"])):
        if review["user"]["id"] == pr["user"]["id"]:
            continue
        if review["state"] in {"CHANGES_REQUESTED", "APPROVED", "DISMISSED"}:
            latest[review["user"]["id"]] = review
    demand(not any(r["state"] == "CHANGES_REQUESTED" for r in latest.values()), "changes requested")
    runs = [r for r in checks if str(r["app"]["id"]) == app_id and r["name"] == "Project / Peer review"
            and r["head_sha"] == head]
    demand(bool(runs), "missing project review check")
    run = max(runs, key=lambda r: r["id"])
    demand(run["conclusion"] == "success", "review check not successful")
    receipt = json.loads(run["external_id"])
    demand(receipt["pr"] == pr["number"] and receipt["directory"] == directory,
           "different PR or directory")
    reviewer = latest.get(receipt["reviewer"])
    demand(reviewer and reviewer["state"] == "APPROVED" and reviewer["commit_id"] == head
           and reviewer["id"] == receipt["review"], "missing current independent approval")


def inventory(entries, directory):
    target_parts(directory)
    modules = []
    for mode, status, path in entries:
        demand(mode == "100644" and status == "A", "changes must add regular files only")
        if directory.endswith("/"):
            demand(re.fullmatch(re.escape(directory) + r"(?:[A-Za-z][A-Za-z0-9_]*/)*[A-Za-z][A-Za-z0-9_]*\.lean", path),
                   "file outside assigned submission directory")
        else:
            demand(path == directory, "expected exactly the assigned Lean file")
        modules.append(path[5:-5].replace("/", "."))
    demand(modules and len({m.casefold() for m in modules}) == len(modules), "empty or ambiguous submission")
    return sorted(modules)


def git(*args):
    return subprocess.check_output(["git", *args]).decode().strip()


def changed(base, head):
    raw = subprocess.check_output(["git", "diff", "--no-renames", "--raw", "-z", base + "..." + head])
    fields = raw.decode().split("\0")
    for i in range(0, len(fields)-1, 2):
        _, mode, _, _, status = fields[i].split()
        yield mode, status, fields[i+1]


def dependencies(modules, read_source):
    """Resolve explicit project imports from trusted base, never from build output."""
    pending = list(modules)
    visited = set()
    while pending:
        module = pending.pop()
        if module in visited:
            continue
        visited.add(module)
        demand(len(visited) <= 1024, "project import limit exceeded")
        for line in read_source(module).splitlines():
            matched = re.fullmatch(r"\s*(?:public\s+)?import\s+(Conjectures(?:\.[A-Za-z_][A-Za-z0-9_]*)+)\s*(?:--.*)?", line)
            if matched:
                pending.append(matched[1])
    return sorted(visited.difference(modules))


def check_live():
    number = int(os.environ["PR_NUMBER"])
    head, base, folder = (os.environ[k] for k in ("REVIEWED_HEAD", "GITHUB_SHA", "SUBMISSION_DIRECTORY"))
    demand(re.fullmatch("[0-9a-f]{40}", head) and re.fullmatch("[0-9a-f]{40}", base), "invalid revision")
    repo = os.environ["GITHUB_REPOSITORY"]
    def read(path):
        req = urllib.request.Request(f"https://api.github.com/repos/{repo}/{path}",
                                     headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"]})
        with urllib.request.urlopen(req, timeout=20) as response:
            return json.load(response)
    pr = read(f"pulls/{number}")
    reviews = read(f"pulls/{number}/reviews?per_page=100")
    checks = read(f"commits/{head}/check-runs?per_page=100&filter=all")
    demand(len(reviews)<100 and checks["total_count"]<=100, "incomplete review inventory")
    check_review(pr, reviews, checks["check_runs"], app_id=os.environ["PROJECT_APP_ID"],
                 head=head, base=base, directory=folder, read=read)
    if "--inventory" in sys.argv:
        demand(git("rev-parse", "HEAD") == base, "runner is not at base")
        root, _ = target_parts(folder)
        names = subprocess.check_output(["git", "ls-tree", "--name-only", "-z", base, "--", root+"/"])
        check_unused(folder, [name.decode().rsplit("/", 1)[-1] for name in names.split(b"\0")])
        modules = inventory(changed(base, head), folder)
        demand(len(modules) == pr["changed_files"], "incomplete diff")
        def source(module):
            revision = head if module in modules else base
            return git("show", revision + ":lean/" + module.replace(".", "/") + ".lean")
        print(json.dumps(dict(modules=modules, imports=dependencies(modules, source))))


if __name__ == "__main__":
    check_live()
