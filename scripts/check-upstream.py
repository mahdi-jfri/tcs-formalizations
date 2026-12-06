#!/usr/bin/env python3
"""Verify every vendored upstream source against the shared inventory vendor/UPSTREAM.json.

Run from any directory:
    python3 scripts/check-upstream.py

IPPSPACE, Toda, and PCP depend on this Complexitylib snapshot (CSLib is a Lake dependency)."""
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
upstream = json.loads((root / "vendor/UPSTREAM.json").read_text())
recorded = set()
snapshots = [upstream, *upstream.get("external_snapshots", [])]
counts = []
for snapshot in snapshots:
    if "license_path" in snapshot:
        actual_license = hashlib.sha256((root / snapshot["license_path"]).read_bytes()).hexdigest()
        if actual_license != snapshot["license_sha256"]:
            raise SystemExit(f"Upstream license modified: {snapshot['license_path']}")
    unchanged = 0
    changed = 0
    for entry in snapshot["vendored_files"]:
        local_path = entry["local_path"]
        if local_path != "vendor/" + entry["upstream_path"]:
            raise SystemExit(f"Invalid upstream path provenance: {local_path}")
        changes = entry.get("changes")
        if changes == "none":
            if "upstream_sha256" in entry:
                raise SystemExit(f"Unchanged entry should not set upstream_sha256: {local_path}")
            unchanged += 1
        else:
            if not isinstance(changes, str) or not changes.strip():
                raise SystemExit(f"Changed entry missing description: {local_path}")
            upstream_sha = entry.get("upstream_sha256")
            if not isinstance(upstream_sha, str) or len(upstream_sha) != 64:
                raise SystemExit(f"Changed entry missing valid upstream_sha256: {local_path}")
            changed += 1
        if local_path in recorded:
            raise SystemExit(f"Duplicate upstream provenance: {local_path}")
        recorded.add(local_path)
        path = root / entry["local_path"]
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        if actual != entry["sha256"]:
            raise SystemExit(f"Upstream snapshot modified: {entry['local_path']}")
    counts.append((snapshot, unchanged, changed))
present = {str(path.relative_to(root)) for path in (root / "vendor").rglob("*.lean")}
if present != recorded:
    raise SystemExit(f"Upstream inventory mismatch: unrecorded={sorted(present - recorded)}, "
                     f"missing={sorted(recorded - present)}")
for snapshot, unchanged, changed in counts:
    total = len(snapshot["vendored_files"])
    print(f"Upstream snapshot verified: {total} files ({unchanged} unchanged, {changed} changed) "
          f"from {snapshot['repository']} at {snapshot['revision']}")
