"""Regression tests for the CI reporting rules in ARCHITECTURE.md sections 8, 10 and 11."""

import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile
import unittest
import xml.etree.ElementTree as ET
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
RUNNER = ROOT / "tests/runner"
ticks = runpy.run_path(str(RUNNER / "tick_tables.py"))
heat = runpy.run_path(str(RUNNER / "heatmap.py"))
check = runpy.run_path(str(RUNNER / "check_equal.py"))
panels = runpy.run_path(str(RUNNER / "panels.py"))


class Reporting(unittest.TestCase):
    def test_registered_contracts_have_reviewable_sections_and_links(self):
        docs = {p.name: p.read_text() for p in (ROOT / "docs/reference").glob("*.md")}
        for claim in check["read_claims"](ROOT):
            with self.subTest(module=claim["expectedModule"]):
                section = check["function_section"](docs[claim["document"]], claim["function"])
                for heading in ("Caller must", "Function does", "Function never", "Proofs"):
                    self.assertIn(f"### {heading}\n", section)
                self.assertRegex(section, r"(?m)^- Role: L[0-3]\.$")
                self.assertIn(f"(../../lean/{check['module_path'](claim['expectedModule'])})", section)

    def test_signing_reference_replays_on_each_identity_provider(self):
        plan = check["identity_support_plan"](ROOT, check["read_claims"](ROOT))
        self.assertEqual(set(plan), set(check["IDENTITY_SCOPES"].values()))
        for isa, modules in plan.items():
            self.assertIn("Reference.Discv5IDSign", modules)
            self.assertIn("Models.Discv5OnWhoareyou", modules)
            self.assertEqual("ImportedProofs.Secp256k1Sign.LoanSail" in modules, isa == "riscv64")
            linux = "ImportedProofs.Secp256k1Sign.Linux"
            for part in ("Retire", "MacDecode", "MacEntry", "MacKey", "MacFinish", "MacStep",
                         "MacRetired", "MacRun", "SHAOffsets", "SHA",
                         "PointMul", "PointAdd", "PointDouble", "FieldMul", "FieldAdd", "FieldSub",
                         "Affine", "Power", "Product", "Lift", "ECDH", "Public",
                         "Verify", "Decompress", "Body", "Curve", "Consumers", "Field",
                         "Text", "Trace", "Transfer", "Pair"):
                self.assertEqual(linux + part in modules, isa == "riscv64")
            actual = {module for module in modules if module.startswith(linux + "Part")}
            expected = {linux + f"Part{i}" for i in range(38)} if isa == "riscv64" else set()
            self.assertEqual(actual, expected)
            for target in plan:
                for part in (*check["SIGNING_CALLS"][target], *check["RECORD_CALLS"][target],
                             *check["CHANGE_CALLS"][target]):
                    name = f"ImportedProofs.Secp256k1Sign.{part}{target.upper()}"
                    self.assertEqual(name in modules, target == isa)
                    self.assertTrue((ROOT / "lean" / check["module_path"](name)).is_file())
                name = f"Proofs.Discv5OnWhoareyou{target.upper()}Draw"
                self.assertEqual(name in modules, target == isa)
                for suffix in ("Supplier", "SupplierTrace"):
                    name = f"Proofs.{check['IDENTITY_SUPPORT_PREFIX'][target]}{suffix}"
                    self.assertEqual(name in modules, target == isa)
                for suffix in ("Supplier", "PeerTrace"):
                    name = f"Proofs.Discv5DeriveKeys{target.upper()}{suffix}"
                    self.assertEqual(name in modules, target == isa)
                for prefix in ("Supplier", "Wrapper", "Path", "Status", "Entry", "Hash", "Setup", "Launch", "Return", "Loan", "Keep"):
                    module = f"ImportedProofs.Secp256k1Sign.{prefix}{target.upper()}"
                    self.assertEqual(module in modules, target == isa)
            self.assertIn("Proofs.Discv5IDVerifySupplierPublic", modules)
            self.assertIn("Proofs.Discv5DeriveKeysSupplierDisclosure", modules)
            self.assertIn("Models.Discv5IDSign", modules)
            self.assertIn("Models.Discv5IDSignArchive", modules)
            self.assertIn("Models.Discv5RecordBuild", modules)
            self.assertIn("Models.Discv5RecordChange", modules)
            self.assertIn("Models.Discv5Init", modules)
            self.assertIn("Reference.Discv5Init", modules)
            self.assertIn("ImportedProofs.Secp256k1Sign.InitStatus", modules)
            for part in check["RECORD_SHARED"]:
                self.assertIn("ImportedProofs.Secp256k1Sign." + part, modules)
            self.assertIn("ImportedProofs.Secp256k1Sign.WrapperInput", modules)
            self.assertIn("Reference.Discv5RecordBuild", modules)
            self.assertIn("Reference.Discv5RecordChange", modules)
            self.assertIn("Proofs.Discv5RecordBuild", modules)
            for part in ("PinnedScan", "Identity", "Mac", "Schedule", "Scalar", "Round",
                         "Bridge", "Record", "Changes", "Outcome", "Selection",
                         "SupplierCurve", "SupplierNonce", "SupplierScan", "SupplierResult",
                         "SupplierPublish", "SupplierMemory", "Payload"):
                self.assertIn(f"ImportedProofs.Secp256k1Sign.{part}", modules)

    def test_record_archive_requires_all_calls_and_rejects_wrong_bytes(self):
        checker = runpy.run_path(str(RUNNER / "check_signing_images.py"))
        for isa in ("arm64", "x86_64"):
            table = "00000100 t discv5_record_build\n"
            size = checker["RECORD_SIZE"][isa]
            expected = bytes(i % 256 for i in range(size))
            relocs = [(0x100 + site + int(isa == "x86_64"), checker["TYPES"][isa]["windows"], symbol)
                      for site, symbol in zip(checker["RECORD_SITES"][isa], checker["RECORD_CALLEES"], strict=True)]

            def check(body, entries):
                checker["check_record_object"]("test.a", isa, "windows", table, 0x100, body, entries, expected)

            check(expected, relocs)
            for i in range(11):
                with self.subTest(isa=isa, missing=i), self.assertRaises(ValueError):
                    check(expected, relocs[:i] + relocs[i+1:])
            for offset in (0, size // 2, size - 1):
                tampered = bytearray(expected)
                tampered[offset] ^= 1
                with self.subTest(isa=isa, offset=offset), self.assertRaises(ValueError):
                    check(tampered, relocs)

    def test_riscv_record_archive_requires_the_loop_and_failure_branches(self):
        checker = runpy.run_path(str(RUNNER / "check_signing_images.py"))
        table = ("00000000 t discv5_record_build\n0000002e t .loop\n0000006a t .done\n"
                 "00000126 t .restore\n000000ce t .status\n")
        image = bytes(328)
        entries = [(50, "R_RISCV_BRANCH", ".done"), (104, "R_RISCV_RVC_JUMP", ".loop"),
                   (120, "R_RISCV_BRANCH", ".restore"), (200, "R_RISCV_BRANCH", ".status"),
                   (206, "R_RISCV_RVC_BRANCH", ".restore"), (270, "R_RISCV_BRANCH", ".restore"),
                   (326, "R_RISCV_ALIGN", "*ABS*+0xe")]
        for site, name in zip((36, 78, 94, 134, 146, 172, 190, 220, 236, 248, 284),
                              checker["RECORD_CALLEES"], strict=True):
            entries.extend(((site, "R_RISCV_CALL_PLT", name), (site, "R_RISCV_RELAX", "*ABS*")))

        def check(relocs):
            checker["check_record_object"]("test.a", "riscv64", "linux", table, 0, image, relocs, image)

        check(entries)
        for i in range(len(entries)):
            with self.subTest(missing=i), self.assertRaises(ValueError):
                check(entries[:i] + entries[i+1:])
        with self.assertRaises(ValueError):
            check([entries[0], (104, "R_RISCV_RVC_JUMP", ".restore"), *entries[2:]])

    def test_step_stack_walk(self):
        stack = check["IMPORTED"]["SIGN_CHECK"]["STEP_STACK"]
        walk = stack["stack_profile"]
        code = ("10: e8 0b 00 00 00\tcallq\t0x20 <service>\n15: c3\tretq\n"
                "20: 48 83 ec 10\tsubq\t$16, %rsp # immediate\n"
                "24: 48 83 c4 10\taddq\t$16, %rsp\n28: c3\tretq")
        with patch("subprocess.check_output", return_value=code):
            self.assertEqual(walk("node", "x86_64", 16, {0: 32}), {"peak": 32, "frames": [[8, 24]]})
            with self.assertRaisesRegex(ValueError, "edges"):
                walk("node", "x86_64", 16, {0: 34})
        for body, reason in [
                ("10: e8 fb ff ff ff\tcallq\t0x10", "recursive"),
                ("10: ff d0\tcallq\t*%rax", "unresolved"),
                ("10: 90\tnop", "no instruction"),
                ("10: 89 c4\tmovl\t%eax, %esp", "stack adjustment"),
                ("10: 50\tpushq\t%rax\n11: c3\tretq", "invalid return"),
                ("10: 74 01\tje\t0x13\n12: 50\tpushq\t%rax\n13: 58\tpopq\t%rax\n14: c3\tretq",
                 "conflicting depths")]:
            with self.subTest(body=body), patch("subprocess.check_output", return_value=body):
                with self.assertRaisesRegex(ValueError, reason):
                    walk("runner", "x86_64", 16, {})
        delta = stack["stack_delta"]
        self.assertEqual(delta("arm64", "stp", "x29, x30, [sp, #-16]!", None), 16)
        self.assertEqual(delta("arm64", "ldp", "x29, x30, [sp], #16", None), -16)
        self.assertEqual(delta("riscv64", "add", "sp, sp, t0", -4096), 4096)
        with self.assertRaises(ValueError):
            delta("riscv64", "add", "sp, sp, t0", None)

    def test_step_binds_validation_reseed_handlers_and_final_calls(self):
        registered = check["read_claims"](ROOT)
        helper = check["IMPORTED"]["SIGN_CHECK"]
        expected = ["discv5_owned_key", "discv5_reseed", "discv5_on_datagram", "discv5_on_add_node",
                    "discv5_lookup_start", "discv5_record_change", "discv5_timers", "discv5_wakeup"]
        for scope, isa in check["IDENTITY_SCOPES"].items():
            claim = helper["node_registration"](isa, helper["STEP"])
            ordered = check["proof_order"](check["scoped_claims"](registered, scope))
            (step, deps), = [(c, d) for c, d in ordered if c["function"] == "discv5_step"]
            self.assertEqual(claim, step)
            self.assertNotIn(step, check["owned_claims"](registered, isa))
            self.assertIsNone(check["imported_call"](step))
            calls = step["localCalls"]
            self.assertEqual([c["function"] for c in calls], expected)
            self.assertTrue(set(expected) <= {d["function"] for d in deps})
            for i, call in enumerate(calls):
                site = call["offset"]
                self.assertEqual(helper["archive_site"](isa, "discv5_step", site),
                                 site + (4 * i if isa == "riscv64" else 0))
                for change in ([], [dict(call, offset=site + 4)], [dict(call, function=expected[i-1])]):
                    with self.subTest(isa=isa, site=site, patch=change), self.assertRaises(ValueError):
                        check["imported_call"](dict(step, localCalls=calls[:i] + change + calls[i+1:]))

    def test_record_change_requires_both_copies_and_all_failure_edges(self):
        checker = runpy.run_path(str(RUNNER / "check_signing_images.py"))
        table = ("00000000 t discv5_record_change\n0000005a t .entry\n00000070 t .gate\n"
                 "0000009e t .restore\n00000094 t .undo\n000000b0 t .done\n")
        entries = [(70, "R_RISCV_BRANCH", ".entry"), (88, "R_RISCV_RVC_JUMP", ".gate"),
                   (112, "R_RISCV_RVC_BRANCH", ".restore"), (134, "R_RISCV_RVC_BRANCH", ".undo"),
                   (146, "R_RISCV_RVC_JUMP", ".done"), (206, "R_RISCV_ALIGN", "*ABS*+0xe")]
        for site, name in zip((56, 80, 104, 126, 138, 168),
                              checker["CHANGE_CALLEES"], strict=True):
            entries.extend(((site, "R_RISCV_CALL_PLT", name), (site, "R_RISCV_RELAX", "*ABS*")))

        def check(relocs, body=bytes(208)):
            checker["check_record_object"]("test.a", "riscv64", "linux", table, 0, body,
                                           relocs, bytes(208), "discv5_record_change")

        check(entries)
        for i in range(len(entries)):
            with self.subTest(missing=i), self.assertRaises(ValueError):
                check(entries[:i] + entries[i+1:])
        with self.assertRaises(ValueError):
            check(entries[:3] + [(134, "R_RISCV_RVC_BRANCH", ".restore")] + entries[4:])
        with self.assertRaises(ValueError):
            check(entries, bytes(207) + b"\x01")

    def test_record_change_link_checks_each_call_against_the_loaded_symbol(self):
        checker = runpy.run_path(str(RUNNER / "check_signing_images.py"))
        start = 0x2000
        destinations = {"discv5_copy": 0x1000, "discv5_set_endpoint": 0x1100,
                        "discv5_entry_set": 0x1200, "discv5_record_build": 0x1300,
                        "discv5_emit_record": 0x1400}
        symbols = "2000 t discv5_record_change\n" + "".join(
            f"{address:x} t {name}\n" for name, address in destinations.items())
        code = bytearray(167)
        sites = {46: 0x1000, 65: 0x1100, 91: 0x1200, 108: 0x1300, 121: 0x1400, 147: 0x1000}
        for site, target in sites.items():
            code[site:site+5] = b"\xe8" + (target - start - site - 5).to_bytes(4, "little", signed=True)

        def check(data):
            def read(pc, size):
                self.assertEqual((pc, size), (start, len(code)))
                return data

            return checker["check_change_link"]("test", "x86_64", "linux", symbols, read,
                                                {("x86_64", "discv5_record_change"): data})

        with patch.dict(checker["TOOLS"], {"check_linked_mapping": lambda *args: None}):
            self.assertEqual(check(code)["localCalls"], sites)
            for site in sites:
                # Even an identical model and artifact must reach the named callee.
                wrong = code.copy()
                wrong[site+1] ^= 1
                with self.subTest(site=site), self.assertRaisesRegex(ValueError, "RecordChange misses"):
                    check(wrong)

    def test_init_link_binds_each_call_and_the_shared_literals(self):
        checker = runpy.run_path(str(RUNNER / "check_signing_images.py"))
        start = 0x4000
        pool = start - 3952
        literals = b"idv4ip" + bytes(18) + b"secp256k1"
        targets = {name: 0x1000 + i * 0x100 for i, name in enumerate(checker["INIT_CALLEES"])}
        symbols = "4000 T discv5_init\n" + "".join(
            f"{dest:x} t {name}\n" for name, dest in targets.items())
        sites = dict(zip(checker["INIT_SITES"]["x86_64"], checker["INIT_CALLEES"], strict=True))
        body = bytearray(371)
        for site, name in sites.items():
            disp = targets[name] - start - site - 5
            body[site:site+5] = b"\xe8" + disp.to_bytes(4, "little", signed=True)

        def check(code, data):
            def read(pc, length):
                return {(start, 371): code, (pool, 33): data}[pc, length]

            models = {("x86_64", "discv5_init.linuxNode"): code, ("x86_64", "discv5_init.pool"): literals}
            return checker["check_init_link"]("test", "x86_64", "linux", "linuxNode", symbols, read, models)

        with patch.dict(checker["TOOLS"], {"check_linked_mapping": lambda *args: None}):
            self.assertEqual(check(body, literals)["calls"], {i: targets[name] for i, name in sites.items()})
            for i in sites:
                wrong = body.copy()
                wrong[i+1] ^= 1
                with self.subTest(site=i), self.assertRaisesRegex(ValueError, "Init misses"):
                    check(wrong, literals)
            for i in (0, 2, 24, 32):
                wrong = bytearray(literals)
                wrong[i] ^= 1
                with self.subTest(byte=i), self.assertRaisesRegex(ValueError, "Init literal pool"):
                    check(body, wrong)

    def test_sign_archive_checks_native_relocations_and_domain(self):
        checker = runpy.run_path(str(RUNNER / "check_signing_images.py"))
        for isa, system in (("arm64", "windows"), ("x86_64", "macos")):
            start = 0x1300
            name = "_discv5_id_sign" if system == "macos" else "discv5_id_sign"
            table = f"00001300 T {name}\n00000df0 T _discv5_packet_encode\n"
            delta = checker["LOCAL"][isa][1]
            expected = bytearray(184 if isa == "arm64" else 171)
            image = bytearray(start)
            image[start + delta:start + delta + 27] = b"discovery v5 identity proof"
            if isa == "arm64":
                offsets = (64, 76, 88, 100, 120, 136)
                target = "crypto_secp256k1_sign"
            else:
                offsets = (48, 64, 80, 96, 119, 138)
                target = "_crypto_secp256k1_sign"
                expected[38:42] = (0x318).to_bytes(4, "little")
            names = ("discv5_copy",) * 4 + ("discv5_hash", target)
            relocs = [(start + off, checker["TYPES"][isa][system], symbol)
                      for off, symbol in zip(offsets, names, strict=True)]
            if system == "macos":
                relocs.append((start + 38, "X86_64_RELOC_SIGNED", "_discv5_packet_encode"))
            image.extend(expected)
            check_object = checker["check_sign_object"]
            check_object("test.a", isa, system, table, 0, image, relocs, expected)
            for index in range(len(relocs)):
                with self.subTest(isa=isa, missing=index), self.assertRaises(ValueError):
                    check_object("test.a", isa, system, table, 0, image, relocs[:index] + relocs[index+1:], expected)
            for off in (delta, 3, len(expected) - 1):
                bad = image.copy()
                bad[start + off] ^= 1
                with self.subTest(isa=isa, offset=off), self.assertRaises(ValueError):
                    check_object("test.a", isa, system, table, 0, bad, relocs, expected)

    def test_riscv_sign_archive_rejects_wrong_fetch_padding_and_relocations(self):
        checker = runpy.run_path(str(RUNNER / "check_signing_images.py"))
        start = 0x1a8
        table = ("000001a8 T discv5_id_sign\n00000000 t .domain\n"
                 "000001cc t .anchor\n00000230 t .restore\n")
        expected = bytes(range(164))
        image = b"discovery v5 identity proof".ljust(start, b"\0") + expected
        pairs = [(0x24, "R_RISCV_PCREL_HI20", ".domain"),
                 (0x28, "R_RISCV_PCREL_LO12_I", ".anchor"),
                 (0x82, "R_RISCV_BRANCH", ".restore")]
        pairs.extend((pc, "R_RISCV_CALL_PLT", "discv5_copy") for pc in (0x2e, 0x3c, 0x4a, 0x58))
        pairs.extend(((0x6a, "R_RISCV_CALL_PLT", "discv5_hash"),
                      (0x78, "R_RISCV_CALL_PLT", "crypto_secp256k1_sign")))
        pairs.extend((pc, "R_RISCV_RELAX", "*ABS*") for pc in (0x24, 0x28, 0x2e, 0x3c, 0x4a, 0x58, 0x6a, 0x78))
        relocs = [(start + pos, kind, target) for pos, kind, target in pairs]

        def verify(data, entries):
            checker["check_riscv_sign_object"]("test.a", table, 0, data, entries, expected)

        verify(image, relocs)
        for pos in (0, start + 1, start + 162, start + 163):
            with self.subTest(offset=pos), self.assertRaises(ValueError):
                verify(image[:pos] + bytes([image[pos] ^ 1]) + image[pos + 1:], relocs)
        for index, (pc, kind, target) in enumerate(relocs):
            with self.subTest(relocation=index), self.assertRaises(ValueError):
                verify(image, relocs[:index] + [(pc + 2, kind, target)] + relocs[index + 1:])
        with self.assertRaises(ValueError):
            verify(image, relocs + [relocs[0]])

    def test_identity_vectors_require_local_record_inputs(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            paths = [base / name for name in ("handshake.bin", "init.bin", "step.bin", "packet.bin")]
            args = SimpleNamespace(id_verify_vectors=paths[0], trusted=ROOT)
            for missing in paths:
                for path in paths:
                    path.write_bytes(b"" if path == missing else b"x")
                with self.assertRaisesRegex(ValueError, "nonempty handshake, init, step and packet"):
                    check["check_identity_vectors"](args, "image", base / "lean", "lib")
            paths[-1].write_bytes(b"x")
            with patch("subprocess.run") as run:
                check["check_identity_vectors"](args, "image", base / "lean", "lib")
            self.assertEqual(run.call_count, 3)
            for call, name, files in zip(run.call_args_list, ("IDVerifyVectors", "DatagramVectors", "StepVectors"),
                                         (paths[:3], [paths[3], paths[2]], [])):
                runner = ROOT / f"tests/runner/lean/{name}.lean"
                self.assertTrue(call.kwargs["check"])
                self.assertEqual(call.args[0][-len(files)-1:], list(map(str, [runner, *files])))

    def test_init_requires_all_twelve_edges_in_identity_scope(self):
        registered = check["read_claims"](ROOT)
        helper = check["IMPORTED"]["SIGN_CHECK"]
        for scope, isa in check["IDENTITY_SCOPES"].items():
            ordered = check["proof_order"](check["scoped_claims"](registered, scope))
            (claim, deps), = [(c, d) for c, d in ordered if c["function"] == "discv5_init"]
            self.assertEqual(claim, helper["init_registration"](isa))
            self.assertNotIn(claim, check["owned_claims"](registered, isa))
            local = claim["localCalls"]
            spec = check["imported_call"](claim)
            imports = check["IMPORTED"]["import_leaves"](spec)
            self.assertEqual((len(local), len(imports)), (10, 2))
            self.assertTrue({c["function"] for c in local} <= {d["function"] for d in deps})
            edges = sorted((c["offset"], c.get("function", c.get("symbol"))) for c in local + imports)
            self.assertEqual(edges, list(zip(helper["INIT_SITES"][isa], helper["INIT_CALLEES"], strict=True)))
            for i, (site, _) in enumerate(edges):
                self.assertEqual(helper["archive_site"](isa, claim["function"], site),
                                 site + (4 * i if isa == "riscv64" else 0))
            for i in range(len(local)):
                with self.subTest(isa=isa, site=i), self.assertRaises(ValueError):
                    check["imported_call"](dict(claim, localCalls=local[:i] + local[i+1:]))
            for i in range(len(imports)):
                bad = dict(spec, calls=imports[:i] + imports[i+1:])
                with self.subTest(isa=isa, imported=i), self.assertRaises(ValueError):
                    check["imported_call"](dict(claim, importedCall=bad))

    def test_whoareyou_requires_all_nineteen_calls_in_identity_scope(self):
        registered = check["read_claims"](ROOT)
        helper = check["IMPORTED"]["SIGN_CHECK"]
        name = "discv5_on_whoareyou"
        info = helper["NODE_WRAPPERS"][name]
        for scope, isa in check["IDENTITY_SCOPES"].items():
            ordered = check["proof_order"](check["scoped_claims"](registered, scope))
            (claim, deps), = [(c, d) for c, d in ordered if c["function"] == name]
            self.assertEqual(claim, helper["who_registration"](isa))
            self.assertNotIn(claim, check["owned_claims"](registered, isa))
            local = claim["localCalls"]
            spec = check["imported_call"](claim)
            leaf, = check["IMPORTED"]["import_leaves"](spec)
            self.assertEqual(len(local), 18)
            self.assertEqual(leaf["symbol"], "crypto_secp256k1_public_key")
            self.assertTrue({c["function"] for c in local} <= {d["function"] for d in deps})
            edges = sorted((c["offset"], c.get("function", c.get("symbol"))) for c in local + [leaf])
            self.assertEqual(edges, list(zip(info[isa][1], info["callees"], strict=True)))
            for i, (site, _) in enumerate(edges):
                self.assertEqual(helper["archive_site"](isa, name, site),
                                 site + (4 * i if isa == "riscv64" else 0))
            for i in range(len(local)):
                with self.subTest(isa=isa, site=i), self.assertRaises(ValueError):
                    check["imported_call"](dict(claim, localCalls=local[:i] + local[i+1:]))
            for patch in ({"offset": leaf["offset"] + 4}, {"textSHA256": "0" * 64}):
                with self.subTest(isa=isa, patch=patch), self.assertRaises(ValueError):
                    bad = dict(spec, calls=[dict(leaf, **patch)])
                    check["imported_call"](dict(claim, importedCall=bad))

    def test_datagram_binds_both_copies_and_all_destinations(self):
        registered = check["read_claims"](ROOT)
        helper = check["IMPORTED"]["SIGN_CHECK"]
        for scope, isa in check["IDENTITY_SCOPES"].items():
            ordered = check["proof_order"](check["scoped_claims"](registered, scope))
            (claim, deps), = [(c, d) for c, d in ordered if c["function"] == "discv5_on_datagram"]
            self.assertEqual(claim, helper["node_registration"](isa, helper["DATAGRAM"]))
            self.assertNotIn(claim, check["owned_claims"](registered, isa))
            self.assertIsNone(check["imported_call"](claim))
            calls = claim["localCalls"]
            self.assertEqual([c["function"] for c in calls],
                             ["discv5_copy", "discv5_copy", "discv5_packet_decode",
                              "discv5_on_message_packet", "discv5_on_whoareyou", "discv5_on_handshake"])
            self.assertTrue({c["function"] for c in calls} <= {d["function"] for d in deps})
            for i, call in enumerate(calls):
                raw = helper["archive_site"](isa, claim["function"], call["offset"])
                self.assertEqual(raw, call["offset"] + (4 * i if isa == "riscv64" else 0))
                with self.subTest(isa=isa, site=i), self.assertRaises(ValueError):
                    check["imported_call"](dict(claim, localCalls=calls[:i] + calls[i+1:]))
                with self.subTest(isa=isa, site=i), self.assertRaises(ValueError):
                    changed = dict(call, offset=call["offset"] + 4)
                    check["imported_call"](dict(claim, localCalls=calls[:i] + [changed] + calls[i+1:]))

    def test_record_change_requires_six_local_edges_in_identity_scope(self):
        registered = check["read_claims"](ROOT)
        helper = check["IMPORTED"]["SIGN_CHECK"]
        for scope, isa in check["IDENTITY_SCOPES"].items():
            ordered = check["proof_order"](check["scoped_claims"](registered, scope))
            (claim, deps), = [(c, d) for c, d in ordered if c["function"] == "discv5_record_change"]
            self.assertEqual(claim, helper["change_registration"](isa))
            self.assertNotIn(claim, check["owned_claims"](registered, isa))
            self.assertIsNone(check["imported_call"](claim))
            self.assertTrue(set(helper["CHANGE_CALLEES"]) <= {d["function"] for d in deps})
            calls = claim["localCalls"]
            self.assertEqual(len(calls), 6)
            for i, call in enumerate(calls):
                raw = helper["archive_site"](isa, claim["function"], call["offset"])
                self.assertEqual(raw, call["offset"] + (4 * i if isa == "riscv64" else 0))
                with self.subTest(isa=isa, site=i), self.assertRaises(ValueError):
                    check["imported_call"](dict(claim, localCalls=calls[:i] + calls[i+1:]))
            with self.assertRaises(ValueError):
                check["imported_call"](dict(claim, importedCall=helper["record_registration"](isa)["importedCall"]))

    def test_record_build_requires_every_encoder_copy_hash_and_sign_site(self):
        registered = check["read_claims"](ROOT)
        helper = check["IMPORTED"]["SIGN_CHECK"]
        for scope, isa in check["IDENTITY_SCOPES"].items():
            ordered = check["proof_order"](check["scoped_claims"](registered, scope))
            (claim, deps), = [(c, d) for c, d in ordered if c["function"] == "discv5_record_build"]
            self.assertEqual(claim, helper["record_registration"](isa))
            self.assertNotIn(claim, check["owned_claims"](registered, isa))
            self.assertEqual({c["function"] for c in deps}, {
                "discv5_rlp_uint", "discv5_rlp_bytes", "discv5_rlp_header", "discv5_hash", "discv5_copy"})
            spec = check["imported_call"](claim)
            self.assertTrue(check["IMPORTED"]["identity_import"](spec))
            calls = claim["localCalls"]
            self.assertEqual(len(calls), 10)
            for i in range(len(calls)):
                with self.subTest(isa=isa, index=i), self.assertRaises(ValueError):
                    check["imported_call"](dict(claim, localCalls=calls[:i] + calls[i+1:]))
            wrong = helper["registration"](isa)["importedCall"]
            for changed in (wrong, dict(spec, offset=spec["offset"] + 4), dict(spec, revision="0" * 40),
                            dict(spec, theorem=wrong["theorem"]), dict(spec, textSHA256="0" * 64)):
                with self.assertRaises(ValueError):
                    check["imported_call"](dict(claim, importedCall=changed))
            if isa == "riscv64":
                sites = [helper["archive_site"](isa, claim["function"], pc) for pc in helper["RECORD_SITES"][isa]]
                self.assertEqual(sites, [36, 78, 94, 134, 146, 172, 190, 220, 236, 248, 284])

    def test_enr_uses_the_same_curve_text_as_init_and_identity(self):
        claims = {(c["function"], c["isa"]): c for c in check["read_claims"](ROOT)}
        imported = check["IMPORTED"]

        def leaves(name, isa):
            spec = check["imported_call"](claims[name, isa])
            return {leaf["symbol"]: dict(leaf, revision=leaf.get("revision", spec.get("revision")))
                    for leaf in imported["import_leaves"](spec)}

        for isa in ("arm64", "x86_64", "riscv64"):
            claim = claims["discv5_enr_decode", isa]
            spec = check["imported_call"](claim)
            registered = leaves("discv5_enr_decode", isa)
            for op, owner in (("decompress", "discv5_init"), ("verify", "discv5_id_verify")):
                symbol = "crypto_secp256k1_" + op
                expected = leaves(owner, isa)[symbol]
                for field in ("revision", "textSHA256"):
                    with self.subTest(isa=isa, op=op, field=field):
                        self.assertEqual(registered[symbol][field], expected[field])
                        calls = [dict(leaf, **{field: "0" * len(expected[field])})
                                 if leaf["symbol"] == symbol else leaf for leaf in spec["calls"]]
                        with self.assertRaises(ValueError):
                            check["imported_call"](dict(claim, importedCall=dict(spec, calls=calls)))

    def test_identity_verifier_checks_native_target_and_child_extents(self):
        checker = check["IMPORTED"]["SIGN_CHECK"]
        for claim in check["read_claims"](ROOT):
            if claim["function"] != "discv5_id_verify":
                continue
            isa = claim["isa"]
            spec = check["imported_call"](claim)
            self.assertEqual(spec["revision"], checker["PIN"])
            self.assertEqual(spec["requirements"],
                             f"Crypto.Secp256k1.Verify.{isa.upper()}.secp256k1_verify.requirements")
            for key in ("theorem", "publicTheorem", "requirements", "module", "textSHA256"):
                with self.assertRaises(ValueError):
                    check["imported_call"](dict(claim, importedCall={**spec, key: "missing"}))
            binding = dict(instruction="0x10", destination="0x100", callEncoding="01020304")
            graph = {"crypto_secp256k1_" + suffix: dict(entry=512 + 32 * i, size=16)
                     for i, suffix in enumerate(("lift_x", "point_mul", "point_add", "point_double",
                                                 "point_affine", "mod_pow", "mod_mul", "mod_add", "mod_sub"))}
            graph[spec["symbol"]] = dict(entry=256, sha256=spec["textSHA256"])
            provider = dict(mapped_text=[0, 1024], curve=graph,
                            call=dict(site=16, instruction="01020304", target=256))
            validate = checker["check_verifier_provider"]
            validate(provider, binding, spec)
            for changed in (dict(binding, destination="0x104"), dict(binding, instruction="0x14"),
                            dict(binding, callEncoding="01020305")):
                with self.assertRaises(ValueError):
                    validate(provider, changed, spec)
            with self.assertRaises(ValueError):
                validate(dict(provider, mapped_text=[0, 780]), binding, spec)
            graph[spec["symbol"]]["sha256"] = "0" * 64
            with self.assertRaises(ValueError):
                validate(provider, binding, spec)

    def test_id_sign_owns_pinned_callees_and_layout(self):
        registered = check["read_claims"](ROOT)
        for scope, isa in check["IDENTITY_SCOPES"].items():
            group = check["scoped_claims"](registered, scope)
            (claim, deps), = [(c, d) for c, d in check["proof_order"](group)
                              if c["function"] == "discv5_id_sign"]
            self.assertEqual(claim, check["IMPORTED"]["SIGN_CHECK"]["registration"](isa))
            self.assertNotIn(claim, check["owned_claims"](registered, isa))
            self.assertEqual({c["function"] for c in deps}, {"discv5_copy", "discv5_hash"})
            spec = check["imported_call"](claim)
            self.assertTrue(check["IMPORTED"]["identity_import"](spec))
            self.assertEqual(spec["symbol"], "crypto_secp256k1_sign")
            for altered in (dict(claim, localCalls=claim["localCalls"][1:]),
                            dict(claim, executableExtent=claim["executableExtent"] - 1),
                            dict(claim, importedCall=dict(spec, revision="0" * 40)),
                            dict(claim, importedCall=dict(spec, offset=0)),
                            dict(claim, importedCall=dict(spec, publicTheorem=spec["theorem"])),
                            dict(claim, importedCall=dict(spec, textSHA256="0" * 64))):
                with self.assertRaises(ValueError):
                    check["imported_call"](altered)
            with self.assertRaises(ValueError):
                check["IMPORTED"]["check_receipt"]("linux-" + isa, {}, spec)

    def test_derive_keys_requires_all_six_calls_in_the_identity_scope(self):
        registered = check["read_claims"](ROOT)
        for scope, isa in check["IDENTITY_SCOPES"].items():
            group = check["scoped_claims"](registered, scope)
            (claim, deps), = [(c, d) for c, d in check["proof_order"](group)
                              if c["function"] == "discv5_derive_keys"]
            self.assertEqual(claim["isa"], isa)
            self.assertNotIn(claim, check["owned_claims"](registered, isa))
            self.assertEqual([c["function"] for c in deps], ["discv5_copy"])
            self.assertEqual(len(claim["localCalls"]), 3)
            spec = check["imported_call"](claim)
            leaves = check["IMPORTED"]["import_leaves"](spec)
            self.assertEqual([leaf["symbol"] for leaf in leaves],
                             ["crypto_secp256k1_ecdh", "crypto_hkdf_extract", "crypto_hkdf_expand"])
            for altered in (dict(claim, localCalls=claim["localCalls"][:-1]),
                            dict(claim, importedCall=dict(spec, calls=leaves[:-1])),
                            dict(claim, importedCall=dict(spec, revision="0" * 40)),
                            dict(claim, importedCall=dict(spec, calls=[
                                dict(leaves[0], publicTheorem=leaves[1]["publicTheorem"]), *leaves[1:]]))):
                with self.assertRaises(ValueError):
                    check["imported_call"](altered)

    def test_arm_ecdh_binding_checks_the_pool_and_all_child_calls(self):
        derive = check["IMPORTED"]["DERIVE_CHECK"]
        base = 0x100000
        edge = {"entry": base, "size": 268, "pool": base + 0x1940,
                "textSHA256": derive["HASHES"]["arm64"][0],
                "literals": [(100, base + 0x19a8)],
                "calls": [(52, base + 0xa10), (160, base + 0xbf0), (172, base + 0x1370)]}
        derive["check_curve"]("arm64", edge)
        for bad in (dict(edge, pool=base + 0x1938), dict(edge, literals=[(100, base + 0x19a0)]),
                    dict(edge, textSHA256="0" * 64), dict(edge, size=264),
                    dict(edge, calls=edge["calls"][:-1]), dict(edge, calls=edge["calls"][::-1])):
            with self.assertRaises(ValueError):
                derive["check_curve"]("arm64", bad)

    def test_riscv_ecdh_checks_the_pool_and_all_child_calls(self):
        derive = check["IMPORTED"]["DERIVE_CHECK"]
        base = 0x100000
        edge = {"entry": base, "size": 778, "pool": base + 0x2758,
                "textSHA256": derive["HASHES"]["riscv64"][0],
                "literals": [(358, base + 0x27c0)],
                "calls": [(38, base + 5872), (456, base + 6592), (464, base + 8112)]}
        derive["check_curve"]("riscv64", edge)
        for bad in (dict(edge, pool=base + 0x2750), dict(edge, literals=[(358, base + 0x27b8)]),
                    dict(edge, textSHA256="0" * 64), dict(edge, size=780),
                    dict(edge, calls=edge["calls"][:-1]), dict(edge, calls=edge["calls"][::-1])):
            with self.assertRaises(ValueError):
                derive["check_curve"]("riscv64", bad)

    def test_derive_keys_incomplete_relocations_are_rejected(self):
        derive = check["IMPORTED"]["DERIVE_CHECK"]
        for isa in derive["SITES"]:
            spec = derive["registration"](isa)["importedCall"]
            evidence = {"archive": {"localRelocations": []},
                        "importedCalls": {leaf["symbol"]: {} for leaf in spec["calls"]}}
            with self.assertRaisesRegex(ValueError, "incomplete derive_keys relocation"):
                check["IMPORTED"]["check_receipt"]("linux-" + isa, evidence, spec)

    def test_record_provider_requires_complete_decoder_and_replaces_digest(self):
        include = check["IMPORTED"]["include_record_provider"]
        with tempfile.TemporaryDirectory() as tmp:
            record, mixed = Path(tmp) / "identity", Path(tmp) / "packet"
            digest = Path("EthLib/Cryptography/Hash/Keccak.olean")
            scalar = Path("EthLib/Serialization/Rlp/Scalar.olean")
            for lib in (record, mixed):
                for name in (digest, scalar):
                    (lib / name).parent.mkdir(parents=True, exist_ok=True)
                    (lib / name).write_text(lib.name)
            stale = (mixed / digest).with_suffix(".olean.private")
            stale.write_text("old")
            with self.assertRaises(ValueError):
                include(mixed, str(record), "arm64")
            for name in ("Requirements/Discv5NodesRecordARM64.olean", "Equal/Discv5ENRDecodeARM64.olean"):
                (record / name).parent.mkdir(parents=True, exist_ok=True)
                (record / name).touch()
            include(mixed, str(record), "arm64")
            self.assertEqual((mixed / digest).read_text(), "identity")
            self.assertFalse(stale.exists())
            self.assertEqual((mixed / scalar).read_text(), "packet")

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(directory.name)
        self.doc = Path("docs/reference/example.md")
        self.doc.parent.mkdir(parents=True)
        self.entry = "## Function `f`\n\n- Role: L0.\n\n## Results\n\n" + ticks["MARKER"] + "\n\n"

    def test_global_core_calls_require_the_exact_elf_binding(self):
        relocate = runpy.run_path(str(RUNNER / "check_byte_helper_images.py"))["relocate_text"]
        for isa, site, kind, operand, raw, result in (
            ("arm64", 0, "R_AARCH64_CALL26", "", "00000094", "08000094"),
            ("x86_64", 1, "R_X86_64_PLT32", "-0x4", "e800000000", "e81b000000"),
        ):
            for name in ("discv5_enr_decode", "discv5_packet_encode", "discv5_message_decrypt"):
                symbols = f"00000020 T {name}\n"
                binding = (site, kind, name + operand)
                body = bytearray.fromhex(raw)
                relocate(body, 0, isa, symbols, [binding], {0: name}, elf=True)
                self.assertEqual(body.hex(), result)
                for entries, calls in (([binding, binding], {0: name}), ([binding], {4: name}),
                                       ([binding], {0: "discv5_copy"}), ([(site, kind, name + "-0x8")], {0: name})):
                    with self.assertRaises(ValueError):
                        relocate(bytearray.fromhex(raw), 0, isa, symbols, entries, calls, elf=True)
                with self.assertRaises(ValueError):
                    relocate(bytearray.fromhex(raw), 0, isa, symbols, [binding], {0: name}, elf=False)

    def test_open_requires_two_platform_helpers_and_exact_operations(self):
        claims = check["read_claims"](ROOT)
        opened = [c for c in claims if c["function"] == "discv5_shell_open"]
        self.assertEqual({(c["os"], c["isa"]) for c in opened}, set(ticks["SUPPORTED"]))
        for row in opened:
            calls = check["shell_calls"](row)
            self.assertEqual([c["function"] for c in calls], ["discv5_shell_sockaddr", "discv5_shell_endpoint"])
            with self.assertRaises(ValueError):
                check["shell_calls"]({**row, "localCalls": calls[:-1]})
            with self.assertRaises(ValueError):
                check["shell_calls"]({**row, "executableExtent": row["executableExtent"] + 1})
            env = check["environment_boundary"](row)
            operations = env["operations"]
            self.assertEqual(len(operations), {"linux": 5, "macos": 6, "windows": 10}[row["os"]])
            with self.assertRaises(ValueError):
                check["environment_boundary"]({**row, "environment": {**env, "operations": operations[1:]}})
            if row["os"] == "macos":
                self.assertEqual(operations[0]["symbol"], "___error")
                self.assertEqual(operations[-1]["symbol"], "_close")
                self.assertTrue(all(op["binding"] == "lazy" for op in operations))
            if row["os"] == "windows":
                imports = check["system_windows_socket_imports"](row)
                self.assertEqual([op["symbol"] for op in imports].count("WSAGetLastError"), 2)
                self.assertEqual(imports[-1]["symbol"], "WSACleanup")
            if row["os"] != "linux":
                record = {"symbol": row["function"], "node": {"address": "0x1000"}}
                with self.assertRaises(ValueError):
                    check["environment_evidence"](record, env)
            direct = {check["callee_key"](row, call["function"]) for call in calls}
            self.assertFalse(direct.intersection(check["load_only_proofs"](row)))
            for missing in direct:
                with self.assertRaises(ValueError):
                    check["proof_order"]([c for c in claims if check["claim_key"](c) != missing])

    def test_macos_receive_bindings(self):
        claims = check["read_claims"](ROOT)
        for arch, count in (("arm64", 22), ("x86_64", 20)):
            key = "discv5_shell_receive", arch, "macos"
            row = next(c for c in claims if check["claim_key"](c) == key)
            paths = check["environment_boundary"](row)["operations"]
            self.assertEqual(len(paths), count)
            self.assertEqual([p["symbol"] for p in paths if p["binding"] == "eager"], ["___error"] * 4)
            self.assertEqual(paths[-1]["symbol"], "_close$NOCANCEL")
            calls = check["shell_calls"](row)
            self.assertEqual([c["function"] for c in calls], ["discv5_shell_now", "discv5_shell_endpoint"])
            with self.assertRaises(ValueError):
                check["shell_calls"]({**row, "localCalls": calls[:-1]})
            with self.assertRaises(ValueError):
                check["environment_boundary"]({**row, "environment": {**row["environment"],
                                                                       "operations": paths[:-1]}})
            with self.assertRaises(ValueError):
                check["shell_calls"]({**row, "executableExtent": row["executableExtent"] - 1})
            self.assertTrue(all((call["function"], arch, "macos") not in check["load_only_proofs"](row)
                                for call in calls))

    def test_elf_enr_decode_local_target(self):
        relocate = runpy.run_path(str(RUNNER / "check_byte_helper_images.py"))["relocate_text"]
        name = "discv5_enr_decode"
        symbols = f"0000000000001000 T {name}\n"
        for isa, raw, site, kind, suffix, linked in (
            ("arm64", "00000094", 0x2000, "R_AARCH64_CALL26", "", "00fcff97"),
            ("x86_64", "e800000000", 0x2001, "R_X86_64_PLT32", "-0x4", "e8fbefffff"),
        ):
            edge = (site, kind, name + suffix)
            body = bytearray.fromhex(raw)
            applied = relocate(body, 0x2000, isa, symbols, [edge], {0: name}, elf=True)
            self.assertEqual(body.hex(), linked)
            self.assertEqual(applied[0]["targetSymbol"], name)
            for entries in ([edge, edge], [(site, kind, name + "-0x8")], [(site, kind, "other" + suffix)]):
                with self.assertRaises(ValueError):
                    relocate(bytearray.fromhex(raw), 0x2000, isa, symbols, entries, {0: name}, elf=True)
            with self.assertRaises(ValueError):
                relocate(bytearray.fromhex(raw), 0x2000, isa, symbols, [edge], {0: name})
            with self.assertRaises(ValueError):
                relocate(bytearray.fromhex(raw), 0x2000, isa, symbols, [edge], {0: "other"}, elf=True)

    def test_receive_cleanup_branch(self):
        tools = runpy.run_path(str(RUNNER / "check_byte_helper_images.py"))
        jump = bytes.fromhex("e9 00 01 00 00")
        line = "  1000: e9 00 01 00 00    jmp 0x1105\n"
        with patch("subprocess.check_output", return_value=line):
            tools["check_x86_calls"]("node", 0x1000, jump, {}, tail_jump=(0, 0x1105))
            for invalid in (None, (0, 0x1106), (1, 0x1105)):
                with self.assertRaises(ValueError):
                    tools["check_x86_calls"]("node", 0x1000, jump, {}, tail_jump=invalid)

    def test_direct_vectors_and_build(self):
        log = Path("results-linux-arm64.txt")
        log.write_text("FUNCTION caller PASS\nFUNCTION bad FAIL\nFUNCTION bad PASS\nFUNCTION f PASS extra\n")
        target = Path("linux-arm64")
        target.mkdir()
        (target / "calls.txt").write_text("caller f\n")
        passed = ticks["passed"]
        self.assertEqual(passed(".", ".", "linux", "arm64"), set())
        (target / "libasm-discv5.a").write_bytes(b"archive")
        self.assertEqual(passed(".", ".", "linux", "arm64"), {"caller"})
        log.unlink()
        self.assertEqual(passed(".", ".", "linux", "arm64"), set())

    def test_missing_receipt_clears_old_proofs(self):
        proofs = {("f", isa) for isa, _ in ticks["ISAS"]}
        original = self.entry + ticks["table"]("f", {}, proofs) + "\n"
        self.doc.write_text(original)
        for system in ticks["OSES"]:
            target = system + "-riscv64"
            Path(target).mkdir()
            (Path(target) / "libasm-discv5.a").write_bytes(b"archive")
            Path(f"results-{target}.txt").write_text("FUNCTION f PASS\n")
        ticks["main"](".", ".", None)
        actual = self.doc.read_text()
        self.assertIn("| RISC-V | ✅ |  |  |  |", actual)
        self.assertEqual(actual.count("✅"), 1)
        self.assertEqual(heat["functions"](), [("example", "f", 0)])
        contract = check["contract_text"]
        self.assertEqual(contract(original), contract(actual))
        self.assertNotEqual(contract(original), contract(actual.replace("L0", "L2")))
        self.assertNotEqual(contract(original), contract(actual.replace("Linux", "Other")))

    def test_all_proof_columns_required_on_distinct_isas(self):
        table = ticks["table"]("f", {}, {("f", isa) for isa, _ in ticks["ISAS"]})
        self.doc.write_text(self.entry + table)
        self.assertEqual(heat["functions"](), [("example", "f", 3)])
        columns = ["", "", " `extra` |", "---|", " ✅ |", "  |", "  |"]
        extra = "\n".join(row + col for row, col in zip(table.splitlines(), columns, strict=True))
        self.doc.write_text(self.entry + extra)
        self.assertEqual(heat["functions"](), [("example", "f", 1)])
        for invalid in (table.replace("ARM64", "x86-64"), table.replace("`equal`", "other"), ""):
            self.doc.write_text(self.entry + invalid)
            with self.assertRaises(ValueError):
                heat["functions"]()

    def test_every_supported_os_required(self):
        records = {("f", "arm64"): {"linux-arm64", "macos-arm64"},
                   ("f", "riscv64"): {"linux-riscv64"},
                   ("f", "x86_64"): {"linux-x86_64", "windows-x86_64", "macos-x86_64"}}
        self.assertEqual(ticks["covered_isas"](records), {("f", "riscv64"), ("f", "x86_64")})
        records["f", "arm64"].add("windows-arm64")
        self.assertEqual(ticks["covered_isas"](records), set(records))

    def test_complete_and_partial_counts(self):
        funcs = [("example", f"f{n}", n) for n in range(4)]
        images = heat["images"]("example", funcs, ["example"])
        for theme in ("light", "dark"):
            self.assertIn("1 / 4", images[f"label-example-{theme}.svg"])
            self.assertIn("3 functions proved on at least one ISA", images[f"legend-{theme}.svg"])
        block = heat["block"]("example", funcs, ["example"])
        self.assertIn("1 of 4 functions proved on all seven targets", block)
        self.assertEqual(block.count('href="docs/reference/example.md#function-'), 4)

    def test_regeneration_preserves_reviewed_contracts(self):
        shutil.copytree(ROOT / "docs/reference", self.doc.parent, dirs_exist_ok=True)
        docs = {p: p.read_text() for p in self.doc.parent.glob("*.md")}
        ticks["main"](".", ".", None)
        count = 0
        for path, original in docs.items():
            count += original.count("## Function `")
            self.assertEqual(check["contract_text"](original, reviewed=True),
                             check["contract_text"](path.read_text()), str(path))
        self.assertGreater(count, 0)
        self.assertEqual(len(heat["functions"]()), count)

    def test_stale_and_duplicate_receipts(self):
        path = Path("receipt.json")
        fields = {"candidate": "DISCV5_CANDIDATE_COMMIT", "expectedCommit": "DISCV5_EXPECTED_COMMIT",
                  "ciRun": "GITHUB_RUN_ID", "ciAttempt": "GITHUB_RUN_ATTEMPT"}
        path.write_text(json.dumps(dict.fromkeys(fields, "current")))
        for variable in fields.values():
            with patch.dict(os.environ, {**dict.fromkeys(fields.values(), "current"), variable: "new"}):
                with self.assertRaisesRegex(ValueError, variable):
                    ticks["checked_proofs"](path, {})
        path.write_text('{"checked": [], "checked": []}')
        with self.assertRaisesRegex(ValueError, "duplicate"):
            ticks["checked_proofs"](path, {})

    def test_merge_accepts_earlier_run_attempts_of_same_ci_run(self):
        merger = runpy.run_path(str(ROOT / "tests/runner/merge_equal_receipts.py"))
        metadata = {"candidate": "a" * 40, "expectedCommit": "a" * 40, "toolchain": check["TOOLCHAIN"],
                    "ciRun": "52356796047", "ciAttempt": "2", "permittedAxioms": check["AXIOMS"],
                    "verifierImage": "sha256:" + "1" * 64, "workflowSHA256": "2" * 64}
        fragments = Path("fragments")
        scopes = list(merger["SCOPES"])
        for index, scope in enumerate(scopes):
            directory = fragments / f"equal-fragment-{scope}"
            directory.mkdir(parents=True, exist_ok=True)
            attempt = "1" if index % 2 == 0 else "2"
            (directory / "fragment.json").write_text(json.dumps({
                **metadata, "ciAttempt": attempt, "scope": scope, "checked": [], "corroborated": [],
            }))
        with patch.dict(merger["merge"].__globals__, {
            "CHECK": {**merger["CHECK"], "owned_claims": lambda *_: [], "scoped_claims": lambda *_: []},
        }):
            combined = merger["merge"]([], fragments, Path("build"), metadata)
            self.assertEqual(combined["ciAttempt"], "2")
            for bad_attempt in ("0", "3", "two", ""):
                (fragments / f"equal-fragment-{scopes[0]}/fragment.json").write_text(json.dumps({
                    **metadata, "ciAttempt": bad_attempt, "scope": scopes[0], "checked": [], "corroborated": [],
                }))
                with self.assertRaisesRegex(ValueError, "mismatched equality metadata"):
                    merger["merge"]([], fragments, Path("build"), metadata)

    def test_supplier_handoff_isolated_to_staged_scopes(self):
        handoff = check["supplier_handoff"]
        args = SimpleNamespace(scope="id-verify-riscv64", revision="1" * 40, riscv_source=None,
                               stage_supplier=Path("build.tar.zst"), restore_supplier=None)
        self.assertEqual(handoff(args), ((args.stage_supplier, args.revision), None))
        args.restore_supplier = ("build.tar.zst", "a" * 64)
        with self.assertRaisesRegex(ValueError, "same job"):
            handoff(args)
        args.stage_supplier = None
        self.assertEqual(handoff(args), (None, (Path("build.tar.zst").resolve(), args.revision, "a" * 64)))
        for scope in ("id-verify", "id-verify-x86_64", "id-verify-riscv64",
                      "enr-decode", "enr-decode-x86_64", "enr-decode-riscv64"):
            args.scope = scope
            self.assertEqual(handoff(args), (None, (Path("build.tar.zst").resolve(), args.revision, "a" * 64)))
        args.keccak_source = Path("unreviewed")
        with self.assertRaisesRegex(ValueError, "scope"):
            handoff(args)
        args.keccak_source = None
        args.restore_supplier = ("build.tar.zst", "")
        with self.assertRaisesRegex(ValueError, "digest"):
            handoff(args)
        for scope in ("riscv64", "arm64", "x86_64", "all", "packet-encode-arm64"):
            args.scope = scope
            with self.assertRaisesRegex(ValueError, "scope"):
                handoff(args)

    def test_supplier_digest_binds_both_revisions_targets_and_bytes(self):
        fn = check["IMPORTED"]["supplier_digest"]
        archive = Path("build.tar.zst")
        archive.write_bytes(b"archive")
        claims = ["Proofs.A", "Proofs.B"]
        expected = fn(archive, "review", "source", claims)
        self.assertEqual(fn(archive, "review", "source", reversed(claims)), expected)
        self.assertNotEqual(fn(archive, "old", "source", claims), expected)
        self.assertNotEqual(fn(archive, "review", "old", claims), expected)
        self.assertNotEqual(fn(archive, "review", "source", claims[:1]), expected)
        archive.write_bytes(b"changed")
        self.assertNotEqual(fn(archive, "review", "source", claims), expected)
        restore = check["IMPORTED"]["restore_supplier"]
        with patch.dict(restore.__globals__, {"git": lambda *_: "source"}), patch("subprocess.run") as unpack:
            with self.assertRaisesRegex(ValueError, "wrong proof supplier"):
                restore(Path(), claims, archive, "review", expected)
            unpack.assert_not_called()
        supplier = Path("supplier")
        existing = supplier / ".lake/build/lib/lean/EthLib/Base"
        existing.mkdir(parents=True)
        (existing / "Bytes.olean").write_bytes(b"stale")
        pkg_src = supplier / ".lake/packages/demo/Demo.lean"
        pkg_src.parent.mkdir(parents=True)
        pkg_src.write_text("-- keep\n")
        pkg_build = supplier / ".lake/packages/demo/.lake/build/ir"
        pkg_build.mkdir(parents=True)
        (pkg_build / "Demo.c").write_text("/* stale */\n")
        pkg_js = supplier / ".lake/packages/proofwidgets/.lake/build/js"
        pkg_js.mkdir(parents=True)
        (pkg_js / "lake.trace").write_text("stale\n")
        self.assertIn(Path(".lake/packages/proofwidgets/.lake/build/js"),
                      check["IMPORTED"]["supplier_roots"](supplier))
        current = fn(archive, "review", "source", claims)
        with patch.dict(restore.__globals__, {"git": lambda *_: "source"}), patch("subprocess.run") as unpack:
            restore(supplier, claims, archive, "review", current)
            self.assertFalse((supplier / ".lake/build/lib/lean").exists())
            self.assertFalse(pkg_build.exists())
            self.assertFalse(pkg_js.exists())
            self.assertTrue(pkg_src.is_file())
            unpack.assert_called_once_with(
                ["tar", "--zstd", "--no-same-owner", "-xf", archive], cwd=supplier, check=True)

    def test_supplier_build_cannot_issue_a_fragment(self):
        workflow = (ROOT / check["WORKFLOW"]).read_text()
        self.assertIn("if: github.job != 'riscv-provider'", workflow)
        self.assertIn("needs.riscv-provider.outputs.digest", workflow)
        self.assertIn("needs.riscv-provider.outputs.artifact", workflow)
        needs = panels["needs_of"](ROOT / check["WORKFLOW"])
        self.assertIn("riscv-provider", needs["riscv-identity"])
        self.assertIn("riscv-identity", needs["equal"])
        self.assertIn("x86-enr-provider", needs["x86-enr"])
        self.assertIn("x86-enr", needs["equal"])
        self.assertIn("&& github.job != 'x86-enr-provider'", workflow)
        self.assertIn("needs.x86-enr-provider.outputs.digest", workflow)
        self.assertIn("needs.x86-enr-provider.outputs.artifact", workflow)
        self.assertIn("riscv-enr-provider", needs["riscv-enr"])
        self.assertIn("riscv-enr", needs["equal"])
        self.assertIn("&& github.job != 'riscv-enr-provider'", workflow)
        self.assertIn("needs.riscv-enr-provider.outputs.digest", workflow)
        self.assertIn("needs.riscv-enr-provider.outputs.artifact", workflow)
        for provider, consumer in (
            ("arm64-provider", "arm64-identity"),
            ("x86-provider", "x86-identity"),
            ("arm64-enr-provider", "arm64-enr"),
        ):
            self.assertIn(provider, needs[consumer])
            self.assertIn(consumer, needs["equal"])
            self.assertIn(f"&& github.job != '{provider}'", workflow)
            self.assertIn(f"needs.{provider}.outputs.digest", workflow)
            self.assertIn(f"needs.{provider}.outputs.artifact", workflow)
        self.assertIn("equal-check", needs["equal"])
        self.assertIn("equal", needs["results"])
        for producer, consumers in (
            ("arm64-expected", ("arm64-equal", "arm64-identity", "arm64-enr")),
            ("x86-expected", ("x86-equal", "x86-identity", "x86-enr")),
            ("riscv-expected", ("riscv-equal", "riscv-packet-encode", "riscv-identity", "riscv-enr")),
        ):
            self.assertIn(f"&& github.job != '{producer}'", workflow)
            self.assertIn(f"needs.{producer}.outputs.digest", workflow)
            self.assertIn(f"needs.{producer}.outputs.artifact", workflow)
            for consumer in consumers:
                self.assertIn(producer, needs[consumer])
                self.assertIn(consumer, needs["equal"])
        for seed, consumer in (
            ("arm64-enr-seed", "arm64-enr-provider"),
            ("x86-enr-seed", "x86-enr-provider"),
            ("riscv-enr-seed", "riscv-enr-provider"),
            ("riscv-enr-provider", "riscv-provider"),
        ):
            self.assertIn(f"&& github.job != '{seed}'", workflow)
            self.assertIn(seed, needs[consumer])
            self.assertIn(f"needs.{seed}.outputs.seed-sha256", workflow)
            self.assertIn(f"needs.{seed}.outputs.artifact", workflow)

    def test_expected_handoff_and_digest(self):
        handoff = check["expected_handoff"]
        args = SimpleNamespace(scope="id-verify-riscv64", revision="1" * 40, riscv_source=None,
                               stage_expected=Path("expected.tar.zst"), restore_expected=None)
        self.assertEqual(handoff(args), ((args.stage_expected, args.revision, "riscv64"), None))
        args.restore_expected = ("expected.tar.zst", "b" * 64)
        with self.assertRaisesRegex(ValueError, "same job"):
            handoff(args)
        args.stage_expected = None
        self.assertEqual(handoff(args), (None, (Path("expected.tar.zst").resolve(), args.revision, "riscv64", "b" * 64)))
        for scope, expected_isa in (
            ("enr-decode-riscv64", "riscv64"),
            ("riscv64", "riscv64"),
            ("packet-encode-riscv64", "riscv64"),
            ("arm64", "arm64"),
            ("x86_64", "x86_64"),
        ):
            args.scope = scope
            self.assertEqual(handoff(args), (None, (Path("expected.tar.zst").resolve(), args.revision, expected_isa, "b" * 64)))
        args.scope = "enr-decode-riscv64"
        args.stage_expected = Path("expected.tar.zst")
        args.restore_expected = None
        with self.assertRaisesRegex(ValueError, "identity scope"):
            handoff(args)
        fn = check["IMPORTED"]["expected_digest"]
        archive = Path("expected.tar.zst")
        archive.write_bytes(b"expected-archive")
        digest = fn(archive, "review", "riscv64")
        self.assertNotEqual(fn(archive, "old", "riscv64"), digest)
        self.assertNotEqual(fn(archive, "review", "x86_64"), digest)
        restore = check["IMPORTED"]["restore_expected"]
        with patch("subprocess.run") as unpack:
            with self.assertRaisesRegex(ValueError, "wrong expected build"):
                restore(Path(), archive, "review", "x86_64", digest)
            unpack.assert_not_called()
            restore(Path(), archive, "review", "riscv64", digest)
            unpack.assert_called_once_with(
                ["tar", "--zstd", "--no-same-owner", "-xf", archive], cwd=Path(), check=True)

    def test_manifest_matches_independent_registry(self):
        claims = check["read_claims"](ROOT)
        rows = [{**c, "proof": "equal", "theorem": check["theorem_name"](c)} for c in claims]
        receipt = {"checked": rows, "toolchain": check["TOOLCHAIN"], "permittedAxioms": check["AXIOMS"],
                   "workflowSHA256": hashlib.sha256((ROOT / check["WORKFLOW"]).read_bytes()).hexdigest(),
                   "verifierImage": "sha256:" + "0" * 64}
        validate = ticks["validate_manifest"]
        validate(receipt, check, ROOT)
        for change in ({"toolchain": "other"}, {"permittedAxioms": ["extra"]}, {"workflowSHA256": "old"},
                       {"verifierImage": ""}, {"checked": rows[:-1]},
                       {"checked": [{**rows[0], "theorem": "other"}, *rows[1:]]}):
            with self.assertRaises(ValueError):
                validate({**receipt, **change}, check, ROOT)

    def test_win64_send_binds_exact_calls_and_imports(self):
        claims = check["read_claims"](ROOT)
        claim = next(c for c in claims if c["profile"] == check["SHELL_WINDOWS_X86_SEND"])
        self.assertEqual(check["shell_calls"](claim), [{"offset": 78, "function": "discv5_shell_sockaddr"}])
        self.assertEqual(check["system_windows_send_imports"](claim), [
            {"offset": 123, "symbol": "sendto", "type": "IMAGE_REL_AMD64_REL32"},
            {"offset": 133, "symbol": "WSAGetLastError", "type": "IMAGE_REL_AMD64_REL32"},
        ])
        self.assertEqual(claim["executableExtent"], 166)
        for field in ("offset", "stubDelta", "iatDelta"):
            for index in range(2):
                changed = json.loads(json.dumps(claim))
                changed["environment"]["operations"][index][field] += 1
                with self.subTest(index=index, field=field), self.assertRaises(ValueError):
                    check["system_windows_send_imports"](changed)
        with self.assertRaises(ValueError):
            check["shell_calls"]({**claim, "localCalls": []})
        with self.assertRaises(ValueError):
            check["proof_order"]([c for c in claims if check["claim_key"](c) !=
                                  ("discv5_shell_sockaddr", "x86_64", "windows")])

    def test_identity_builds_pinned_imports_on_a_clean_runner(self):
        for scope, isa in check["IDENTITY_SCOPES"].items():
            claims = check["scoped_claims"](check["read_claims"](ROOT), scope)
            with patch("subprocess.check_output", return_value=""), patch("subprocess.run") as run:
                check["build_expected"](ROOT, claims)
            run.assert_called_once()
            targets = run.call_args.args[0]
            self.assertIn("+EthLib.Networking.Discv5.Message:olean", targets)
            self.assertIn("+EthLib.Networking.Enr.Record:olean", targets)
            self.assertIn("+EthLib.Networking.Enr.Address:olean", targets)
            if isa in ("x86_64", "riscv64"):
                self.assertIn("+EthLib.Networking.Discv5.Distance:olean", targets)
            if isa == "x86_64":
                self.assertIn("+X86.Effects:olean", targets)

    def test_riscv_challenge_checks_all_callees_in_random_environment(self):
        claims = check["scoped_claims"](check["read_claims"](ROOT), "riscv64")
        (caller, deps), = [(c, deps) for c, deps in check["proof_order"](claims) if check["challenge_new"](c)]
        self.assertTrue(check["IMPORTED"]["riscv_overlay"](caller))
        self.assertEqual(len(caller["localCalls"]), 8)
        self.assertEqual({edge["function"] for edge in caller["localCalls"]},
                         {"discv5_copy", "discv5_random", "discv5_node_find", "discv5_store_be"})
        self.assertEqual(caller["localData"], [{"name": "protocol", "site": 96,
                                              "view": "Discv5.ChallengeNew.RISCV64.expectedProtocol"}])
        (draw,) = [child for child in deps if child["function"] == "discv5_random"]
        self.assertTrue(check["IMPORTED"]["riscv_overlay"](draw))
        with patch("subprocess.check_output", return_value=""), patch("subprocess.run") as run:
            check["build_expected"](ROOT, claims)
        targets = run.call_args.args[0]
        for name in ("Equal.Discv5NodeFindRISCV64", "Equal.Discv5StoreBERISCV64",
                     "Proofs.Discv5SetEndpointRISCV64SitePeer", "Proofs.Discv5StoreBEEthLib"):
            self.assertIn(f"+{name}:olean", targets)
        self.assertNotIn("+Requirements.Discv5ChallengeNewRISCV64:olean", targets)

    def test_riscv_packet_decode_requires_exact_callees_and_literal(self):
        claims = check["scoped_claims"](check["read_claims"](ROOT), "riscv64")
        (claim, deps), = [(c, deps) for c, deps in check["proof_order"](claims)
                          if c["function"] == "discv5_packet_decode"]
        self.assertTrue(check["IMPORTED"]["riscv_overlay"](claim))
        self.assertEqual({dep["function"] for dep in deps}, {"discv5_load_be", "discv5_copy"})
        self.assertEqual([edge["offset"] for edge in claim["localCalls"]],
                         [68, 138, 232, 314, 324, 374, 400, 410, 484, 500, 516, 532])
        self.assertEqual(claim["importedCall"]["offset"], 150)
        self.assertEqual(claim["localData"], [{"name": "protocol", "site": 158,
                                               "view": "Discv5.PacketDecode.RISCV64.protocolImage"}])
        for mutation in ({"localCalls": claim["localCalls"][:-1]}, {"localData": []},
                         {"importedCall": dict(claim["importedCall"], offset=158)},
                         {"executableExtent": 626}):
            with self.assertRaises(ValueError):
                check["imported_call"]({**claim, **mutation})
        with patch("subprocess.check_output", return_value=""), patch("subprocess.run") as run:
            check["build_expected"](ROOT, claims)
        self.assertIn("+Equal.Discv5LoadBERISCV64:olean", run.call_args.args[0])
        self.assertNotIn("+Requirements.Discv5PacketDecodeRISCV64:olean", run.call_args.args[0])

    def test_packet_encoder_requires_all_local_and_imported_calls(self):
        registered = check["read_claims"](ROOT)
        for isa, offsets in {"arm64": [464, 564], "x86_64": [544, 684], "riscv64": [388, 470]}.items():
            with self.subTest(isa=isa):
                scope = "packet-encode-" + isa
                claim, = (c for c in check["owned_claims"](registered, scope) if check["packet_encoder"](c))
                self.assertNotIn(claim, check["owned_claims"](registered, isa))
                claims = check["scoped_claims"](registered, scope)
                order = check["proof_order"](claims)
                deps, = [deps for c, deps in order if c == claim]
                loaded = {"discv5_zero"} if isa == "riscv64" else set()
                self.assertEqual({k[0] for k in check["load_only_proofs"](claim)}, loaded)
                self.assertEqual({c["function"] for c in deps}, {"discv5_copy", "discv5_store_be"} | loaded)
                self.assertEqual(len(claim["localCalls"]), 13)
                imports = check["IMPORTED"]["import_leaves"](check["imported_call"](claim))
                self.assertEqual([c["offset"] for c in imports], offsets)
                self.assertEqual([c["symbol"] for c in imports], ["crypto_aes128_ctr", "crypto_aes128_gcm_ae"])
                for mutation in ({"localCalls": claim["localCalls"][:-1]}, {"localData": []},
                                 {"supportModules": []}, {"importedCall": {"imports": imports[::-1]}},
                                 {"executableExtent": claim["executableExtent"] + 4}):
                    with self.assertRaises(ValueError):
                        check["imported_call"]({**claim, **mutation})
                for index, leaf in enumerate(imports):
                    for key in leaf:
                        altered = imports.copy()
                        altered[index] = {k: v for k, v in leaf.items() if k != key}
                        with self.assertRaises(ValueError):
                            check["imported_call"]({**claim, "importedCall": {"imports": altered}})
                native, supplier, graph = check["IMPORTED"]["encode_plan"](ROOT, isa)
                self.assertIn(claim["expectedModule"], graph)
                self.assertIn(claim["supportModules"][0], graph)
                self.assertNotIn(claim["proofModule"], graph)
                self.assertTrue(native.isdisjoint(supplier))
                self.assertFalse(check["IMPORTED"]["riscv_overlay"](claim))
                with patch("subprocess.check_output", return_value=""), patch("subprocess.run") as run:
                    check["build_expected"](ROOT, claims)
                for module in native:
                    self.assertIn(f"+{module}:olean", run.call_args.args[0])
                self.assertNotIn(f"+{claim['expectedModule']}:olean", run.call_args.args[0])

    def test_x86_random_keccak_keeps_the_ordinary_routing_pin(self):
        root = Path("routing")
        modules = check["IMPORTED"]["routing_keccak_sources"](ROOT, root)
        self.assertEqual(modules, [Path("EthLibRouting/Cryptography/Hash/Keccak.lean"),
                                   Path("Reference/Discv5ENRDecodeEthLib.lean"),
                                   Path("Reference/Discv5NodeAddProvenance.lean")])
        for module in modules:
            source = (ROOT / "lean/Imports/ethlib/EthLib/Cryptography/Hash/Keccak.lean"
                      if module == modules[0] else ROOT / "lean" / module)
            translated = (root / module).read_text()
            self.assertNotIn("EthLib.Cryptography.Hash.Keccak", translated)
            self.assertEqual(translated.replace("EthLibRouting.", "EthLib."), source.read_text())

    def test_lookup_distance_uses_the_pinned_byte_order_reader(self):
        root = Path("lookup")
        generate = check["IMPORTED"]["lookup_distance_sources"]
        modules = generate(ROOT, root)
        self.assertEqual(modules, (Path("EthLib/Networking/Discv5/Distance.lean"),
                                   Path("Reference/Discv5LogDistance.lean"),
                                   Path("Proofs/Discv5LogDistanceEthLib.lean")))
        for module in modules:
            provider = ROOT / "lean/Imports/ethlib" if module == modules[0] else ROOT / "lean"
            restored = (root / module).read_text().replace("EthLibPacket.Base.ByteOrder.ofBE",
                                                           "Base.ByteOrder.ofBE")
            self.assertEqual(restored.replace("EthLibPacket.", "EthLib."), (provider / module).read_text())
        for pin in ("ethlib", "ethlib-packet"):
            path = Path("lean/Imports") / pin / "EthLib/Base/ByteOrder.lean"
            path.parent.mkdir(parents=True)
            path.write_text(pin)
        with self.assertRaisesRegex(ValueError, "ordinary ByteOrder pin"):
            generate(Path.cwd(), root)

    def test_ping_uses_the_pinned_byte_order_reader(self):
        root = Path("ping")
        generate = check["IMPORTED"]["ping_load_be_sources"]
        modules = generate(ROOT, root)
        self.assertEqual(modules, [Path("Reference/Discv5LoadBE.lean"), Path("Proofs/Discv5LoadBE.lean")])
        for module in modules:
            source = (ROOT / "lean" / module).read_text()
            self.assertEqual((root / module).read_text(),
                             source.replace("EthLib.Base.ByteOrder", "EthLibPacket.Base.ByteOrder"))
        for pin in ("ethlib", "ethlib-packet"):
            path = Path("lean/Imports") / pin / "EthLib/Base/ByteOrder.lean"
            path.parent.mkdir(parents=True)
            path.write_text(pin)
        with self.assertRaisesRegex(ValueError, "ordinary ByteOrder pin"):
            generate(Path.cwd(), root)

    def test_send_message_provider_and_call_graph(self):
        registered = check["read_claims"](ROOT)
        for scope, isa in check["ENCODE_SCOPES"].items():
            with self.subTest(isa=isa):
                owned = check["owned_claims"](registered, scope)
                self.assertEqual({c["function"] for c in owned},
                                 {"discv5_timers", "discv5_on_pong", "discv5_on_findnode", "discv5_request_end", "discv5_lookup_start", "discv5_lookup_advance", "discv5_request_start", "discv5_requests_resend", "discv5_nodes_pack",
                                  "discv5_nodes_send", "discv5_on_ping", "discv5_on_talkreq", "discv5_reply",
                                  "discv5_send_message", "discv5_packet_encode"})
                sender, = (c for c in owned if c["function"] == "discv5_send_message")
                reply, = (c for c in owned if c["function"] == "discv5_reply")
                talk, = (c for c in owned if c["function"] == "discv5_on_talkreq")
                ping, = (c for c in owned if c["function"] == "discv5_on_ping")
                nodes, = (c for c in owned if c["function"] == "discv5_nodes_send")
                pack, = (c for c in owned if c["function"] == "discv5_nodes_pack")
                self.assertNotIn(pack, check["owned_claims"](registered, isa))
                self.assertEqual([c["function"] for c in pack["localCalls"]],
                                 ["discv5_result_record", "discv5_nodes_send"])
                self.assertNotIn(nodes, check["owned_claims"](registered, isa))
                self.assertEqual([c["function"] for c in nodes["localCalls"]],
                                 ["discv5_reqid_out", "discv5_rlp_uint", "discv5_rlp_header",
                                  "discv5_result_record", "discv5_copy", "discv5_reply"])
                self.assertNotIn(ping, check["owned_claims"](registered, isa))
                self.assertEqual([c["function"] for c in ping["localCalls"]],
                                 ["discv5_msg_field", "discv5_item_uint", "discv5_reqid_out",
                                  "discv5_rlp_uint", "discv5_rlp_bytes", "discv5_rlp_uint", "discv5_reply"])
                self.assertNotIn(talk, check["owned_claims"](registered, isa))
                self.assertEqual([c["function"] for c in talk["localCalls"]], ["discv5_reqid_out", "discv5_reply"])
                self.assertNotIn(reply, check["owned_claims"](registered, isa))
                self.assertEqual([c["function"] for c in reply["localCalls"]],
                                 ["discv5_msg_finish", "discv5_send_message"])
                self.assertNotIn(sender, check["owned_claims"](registered, isa))
                calls = [c["function"] for c in sender["localCalls"]]
                self.assertEqual(calls, ["discv5_random", "discv5_copy", "discv5_session_find",
                                         "discv5_store_be", *(["discv5_random"] * 4),
                                         "discv5_packet_encode", "discv5_send_packet"])
                claims = check["scoped_claims"](registered, scope)
                deps, = (children for c, children in check["proof_order"](claims) if c == sender)
                self.assertEqual({c["function"] for c in deps},
                                 set(calls) | {"discv5_zero", "discv5_action", "discv5_equal"})
                reply_deps, = (children for c, children in check["proof_order"](claims) if c == reply)
                self.assertEqual({c["function"] for c in reply_deps},
                                 {c["function"] for c in deps} |
                                 {"discv5_send_message", "discv5_msg_finish", "discv5_rlp_header"})
                native, supplier, graph = check["IMPORTED"]["encode_plan"](ROOT, isa, message=True, reply=True)
                self.assertIn(reply["expectedModule"], graph)
                self.assertNotIn(reply["proofModule"], graph)
                talk_deps, = (children for c, children in check["proof_order"](claims) if c == talk)
                self.assertEqual({c["function"] for c in talk_deps},
                                 {c["function"] for c in reply_deps} |
                                 {"discv5_reply", "discv5_reqid_out", "discv5_rlp_bytes"})
                native, supplier, graph = check["IMPORTED"]["encode_plan"](
                    ROOT, isa, message=True, reply=True, talk=True, ping=True, nodes=True)
                nodes_deps, = (children for c, children in check["proof_order"](claims) if c == nodes)
                self.assertEqual({c["function"] for c in nodes_deps},
                                 {c["function"] for c in talk_deps} |
                                 {"discv5_result_record", "discv5_rlp_uint"})
                pack_deps, = (children for c, children in check["proof_order"](claims) if c == pack)
                self.assertEqual({c["function"] for c in pack_deps},
                                 {c["function"] for c in nodes_deps} | {"discv5_nodes_send"})
                self.assertIn(nodes["expectedModule"], graph)
                self.assertNotIn(nodes["proofModule"], graph)
                native, supplier, graph = check["IMPORTED"]["encode_plan"](
                    ROOT, isa, message=True, reply=True, talk=True, ping=True, nodes=True, pack=True)
                self.assertIn(nodes["proofModule"], graph)
                advance, = (c for c in owned if c["function"] == "discv5_lookup_advance")
                self.assertNotIn(advance, check["owned_claims"](registered, isa))
                self.assertEqual([c["function"] for c in advance["localCalls"]],
                                 ["discv5_lookup_distances", "discv5_request_start", "discv5_emit_done"])
                children, = (deps for c, deps in check["proof_order"](claims) if c == advance)
                self.assertTrue({call["function"] for call in advance["localCalls"]} <=
                                {c["function"] for c in children})
                lookup_native, _, lookup_graph = check["IMPORTED"]["encode_plan"](
                    ROOT, isa, message=True, requests=True, lookup=True)
                self.assertIn(advance["expectedModule"], lookup_graph)
                self.assertNotIn(advance["proofModule"], lookup_graph)
                self.assertIn(f"Equal.Discv5RequestStart{isa.upper()}", lookup_graph)
                for name in ("LookupDistances", "EmitDone"):
                    self.assertIn(f"Equal.Discv5{name}{isa.upper()}", lookup_native)
                timers, = (c for c in owned if c["function"] == "discv5_timers")
                self.assertNotIn(timers, check["owned_claims"](registered, isa))
                self.assertEqual([c["function"] for c in timers["localCalls"]],
                                 ["discv5_request_end", "discv5_request_start",
                                  "discv5_lookup_start", "discv5_lookup_advance"])
                children, = (deps for c, deps in check["proof_order"](claims) if c == timers)
                self.assertTrue({call["function"] for call in timers["localCalls"]} <=
                                {c["function"] for c in children})
                for provided in ("lookup_start", "request_end"):
                    with self.assertRaisesRegex(ValueError, "both RequestEnd and LookupStart"):
                        check["IMPORTED"]["encode_plan"](ROOT, isa, timers=True, **{provided: True})
                _, _, timer_graph = check["IMPORTED"]["encode_plan"](
                    ROOT, isa, message=True, requests=True, lookup=True,
                    lookup_start=True, request_end=True, timers=True)
                self.assertIn(timers["expectedModule"], timer_graph)
                self.assertNotIn(timers["proofModule"], timer_graph)
                for name in ("RequestEnd", "RequestStart", "LookupStart", "LookupAdvance"):
                    self.assertIn(f"Equal.Discv5{name}{isa.upper()}", timer_graph)
                pong, = (c for c in owned if c["function"] == "discv5_on_pong")
                self.assertNotIn(pong, check["owned_claims"](registered, isa))
                self.assertEqual([c["function"] for c in pong["localCalls"]],
                                 ["discv5_msg_field", "discv5_item_uint", "discv5_load_be",
                                  "discv5_request_match", "discv5_msg_field", "discv5_msg_field",
                                  "discv5_item_uint", "discv5_action", "discv5_copy", "discv5_copy",
                                  "discv5_request_end", "discv5_node_find", "discv5_request_start"])
                children, = (deps for c, deps in check["proof_order"](claims) if c == pong)
                self.assertTrue({call["function"] for call in pong["localCalls"]} <=
                                {c["function"] for c in children})
                pong_native, _, pong_graph = check["IMPORTED"]["encode_plan"](
                    ROOT, isa, message=True, requests=True, lookup=True, request_end=True, on_pong=True)
                self.assertIn(pong["expectedModule"], pong_graph)
                self.assertNotIn(pong["proofModule"], pong_graph)
                for name in ("RequestEnd", "RequestStart"):
                    self.assertIn(f"Equal.Discv5{name}{isa.upper()}", pong_graph)
                for name in ("MsgField", "ItemUInt", "LoadBE", "RequestMatch", "Action", "Copy", "NodeFind"):
                    self.assertIn(f"Equal.Discv5{name}{isa.upper()}", pong_native)
                with self.assertRaisesRegex(ValueError, "RequestEnd provider"):
                    check["IMPORTED"]["encode_plan"](ROOT, isa, on_pong=True)
                find, = (c for c in owned if c["function"] == "discv5_on_findnode")
                self.assertNotIn(find, check["owned_claims"](registered, isa))
                self.assertEqual([c["function"] for c in find["localCalls"]],
                                 ["discv5_msg_field", "discv5_item_uint", "discv5_log_distance",
                                  "discv5_nodes_pack", "discv5_nodes_pack"])
                children, = (deps for c, deps in check["proof_order"](claims) if c == find)
                self.assertTrue({call["function"] for call in find["localCalls"]} <=
                                {c["function"] for c in children})
                find_native, _, find_graph = check["IMPORTED"]["encode_plan"](
                    ROOT, isa, message=True, reply=True, nodes=True, pack=True, on_findnode=True)
                for native_modules, caller_graph in ((pong_native, pong_graph), (find_native, find_graph)):
                    self.assertIn("Proofs.Discv5ItemUIntEthLib", caller_graph)
                    self.assertNotIn("Proofs.Discv5ItemUIntEthLib", native_modules)
                self.assertIn(find["expectedModule"], find_graph)
                self.assertNotIn(find["proofModule"], find_graph)
                self.assertIn(f"Equal.Discv5NodesPack{isa.upper()}", find_graph)
                for name in ("MsgField", "ItemUInt", "LogDistance"):
                    self.assertIn(f"Equal.Discv5{name}{isa.upper()}", find_native)
                with self.assertRaisesRegex(ValueError, "NodesPack provider"):
                    check["IMPORTED"]["encode_plan"](ROOT, isa, on_findnode=True)
                end, = (c for c in owned if c["function"] == "discv5_request_end")
                self.assertNotIn(end, check["owned_claims"](registered, isa))
                self.assertEqual([c["function"] for c in end["localCalls"]],
                                 ["discv5_node_find", "discv5_node_remove",
                                  "discv5_candidate_find", "discv5_lookup_advance"])
                children, = (deps for c, deps in check["proof_order"](claims) if c == end)
                self.assertTrue({call["function"] for call in end["localCalls"]} <=
                                {c["function"] for c in children})
                end_native, _, end_graph = check["IMPORTED"]["encode_plan"](
                    ROOT, isa, message=True, requests=True, lookup=True, request_end=True)
                self.assertIn(end["expectedModule"], end_graph)
                self.assertNotIn(end["proofModule"], end_graph)
                self.assertIn(advance["proofModule"], end_graph)
                for name in ("NodeFind", "NodeRemove", "CandidateFind"):
                    self.assertIn(f"Equal.Discv5{name}{isa.upper()}", end_native)
                with self.assertRaisesRegex(ValueError, "LookupAdvance provider"):
                    check["IMPORTED"]["encode_plan"](ROOT, isa, request_end=True)
                start, = (c for c in owned if c["function"] == "discv5_lookup_start")
                self.assertNotIn(start, check["owned_claims"](registered, isa))
                self.assertEqual([c["function"] for c in start["localCalls"]],
                                 ["discv5_emit_done", "discv5_zero", "discv5_copy",
                                  "discv5_candidate_insert", "discv5_lookup_advance"])
                children, = (deps for c, deps in check["proof_order"](claims) if c == start)
                self.assertTrue({call["function"] for call in start["localCalls"]} <=
                                {c["function"] for c in children})
                start_native, _, start_graph = check["IMPORTED"]["encode_plan"](
                    ROOT, isa, message=True, requests=True, lookup=True, lookup_start=True)
                self.assertIn(start["expectedModule"], start_graph)
                self.assertNotIn(start["proofModule"], start_graph)
                self.assertIn(advance["proofModule"], start_graph)
                self.assertIn(f"Equal.Discv5CandidateInsert{isa.upper()}", start_native)
                with self.assertRaisesRegex(ValueError, "LookupAdvance provider"):
                    check["IMPORTED"]["encode_plan"](ROOT, isa, lookup_start=True)
                request_native, _, request_graph = check["IMPORTED"]["encode_plan"](
                    ROOT, isa, message=True, requests=True)
                self.assertIn(sender["proofModule"], request_graph)
                self.assertIn(f"Equal.Discv5RequestMessage{isa.upper()}", request_native)
                for name, first in (("discv5_request_start", ["discv5_zero", "discv5_copy"]),
                                    ("discv5_requests_resend", ["discv5_equal", "discv5_equal"])):
                    request, = (c for c in owned if c["function"] == name)
                    self.assertNotIn(request, check["owned_claims"](registered, isa))
                    self.assertEqual([c["function"] for c in request["localCalls"]],
                                     first + ["discv5_request_message", "discv5_send_message", "discv5_copy"])
                    self.assertIn(request["expectedModule"], request_graph)
                    self.assertNotIn(request["proofModule"], request_graph)
                    deps, = (cs for c, cs in check["proof_order"](claims) if c == request)
                    self.assertTrue({c["function"] for c in request["localCalls"]} <=
                                    {c["function"] for c in deps})
                self.assertIn(pack["expectedModule"], graph)
                self.assertNotIn(pack["proofModule"], graph)
                self.assertIn(f"Equal.Discv5ResultRecord{isa.upper()}", native)
                self.assertIn("Proofs.Discv5RLPUIntEthLib", native)
                ping_deps, = (children for c, children in check["proof_order"](claims) if c == ping)
                self.assertEqual({c["function"] for c in ping_deps},
                                 {c["function"] for c in talk_deps} |
                                 {"discv5_msg_field", "discv5_item_uint", "discv5_rlp_uint"})
                self.assertIn(ping["expectedModule"], graph)
                self.assertNotIn(ping["proofModule"], graph)
                for name in ("MsgField", "ItemUInt", "RLPUInt"):
                    self.assertIn(f"Equal.Discv5{name}{isa.upper()}", native)
                self.assertIn("Proofs.Discv5LoadBE", native)
                self.assertIn(talk["expectedModule"], graph)
                self.assertNotIn(talk["proofModule"], graph)
                self.assertIn(reply["proofModule"], graph)
                self.assertIn(f"Equal.Discv5ReqidOut{isa.upper()}", native)
                self.assertIn(f"Equal.Discv5RLPBytes{isa.upper()}", native)
                self.assertIn(f"Equal.Discv5MsgFinish{isa.upper()}", native)
                self.assertIn("Proofs.Discv5MsgFinishEthLibMessage", native)
                self.assertTrue(native.isdisjoint(supplier | set(graph)))
                self.assertIn(sender["expectedModule"], graph)
                self.assertIn(sender["proofModule"], graph)
                self.assertIn(f"Equal.Discv5PacketEncode{isa.upper()}", graph)
                self.assertIn(f"Equal.Discv5Random{isa.upper()}", graph)
                self.assertEqual("Proofs.Discv5IDVerifyX86DecoderBridge" in graph, isa == "x86_64")
                with patch("subprocess.check_output", return_value=""), patch("subprocess.run") as run:
                    check["build_expected"](ROOT, claims)
                self.assertNotIn(f"+{sender['expectedModule']}:olean", run.call_args.args[0])
                for module in native:
                    self.assertIn(f"+{module}:olean", run.call_args.args[0])

    def test_enr_scope_checks_complete_provider_and_local_closure(self):
        registered = check["read_claims"](ROOT)
        claims = check["scoped_claims"](registered, "enr-decode")
        claim, = [c for c in check["owned_claims"](registered, "enr-decode") if c["function"] == "discv5_enr_decode"]
        self.assertNotIn(claim, check["owned_claims"](registered, "arm64"))
        self.assertEqual(claim["function"], "discv5_enr_decode")
        self.assertEqual(len(claim["localCalls"]), 10)
        self.assertEqual([leaf["offset"] for leaf in check["IMPORTED"]["import_leaves"](
            check["imported_call"](claim))], [0x74, 0x3dc, 0x478])
        for broken in ({"localCalls": claim["localCalls"][:-1]}, {"executableExtent": 0x4ac},
                       {"importedCall": dict(claim["importedCall"], calls=claim["importedCall"]["calls"][1:])}):
            with self.assertRaises(ValueError):
                check["imported_call"]({**claim, **broken})
        with self.assertRaises(ValueError):
            check["proof_order"]([c for c in claims if c["function"] != "discv5_hash"])
        with patch("subprocess.check_output", return_value=""), patch("subprocess.run") as run:
            check["build_expected"](ROOT, claims)
        for name in ("EthLib.Networking.Enr.Address", "EthLib.Networking.Enr.Record"):
            self.assertIn(f"+{name}:olean", run.call_args.args[0])

    def test_record_callers_use_the_joint_decoder_scope(self):
        registered = check["read_claims"](ROOT)
        for scope, isa in check["ENR_SCOPES"].items():
            claimed = check["owned_claims"](registered, scope)
            self.assertEqual({c["function"] for c in claimed},
                             {"discv5_enr_decode", "discv5_on_add_node", "discv5_nodes_record", "discv5_on_nodes",
                              "discv5_handle_message", "discv5_on_message_packet", "discv5_on_handshake"})
            caller, = (c for c in claimed if c["function"] == "discv5_on_add_node")
            record, = (c for c in claimed if c["function"] == "discv5_nodes_record")
            receive, = (c for c in claimed if c["function"] == "discv5_on_nodes")
            self.assertNotIn(receive, check["owned_claims"](registered, isa))
            self.assertEqual([c["function"] for c in receive["localCalls"]],
                             ["discv5_msg_field", "discv5_item_uint", "discv5_msg_field", "discv5_load_be",
                              "discv5_request_match", "discv5_nodes_record", "discv5_request_end"])
            plan = check["IMPORTED"]["encode_plan"]
            dispatch, = (c for c in claimed if c["function"] == "discv5_handle_message")
            self.assertEqual([call["function"] for call in dispatch["localCalls"]],
                             ["discv5_copy", "discv5_msg_field", "discv5_copy", "discv5_on_ping",
                              "discv5_on_pong", "discv5_on_findnode", "discv5_on_nodes", "discv5_on_talkreq"])
            with self.assertRaisesRegex(ValueError, "five handler"):
                plan(ROOT, isa, dispatch=True, on_nodes=True, on_pong=True)
            with self.assertRaisesRegex(ValueError, "exact decoder"):
                check["imported_call"]({**dispatch, "localCalls": dispatch["localCalls"][:-1]})
            with self.assertRaisesRegex(ValueError, "exact decoder"):
                check["imported_call"]({**dispatch, "importedCall": None})
            handshake, = (c for c in claimed if c["function"] == "discv5_on_handshake")
            self.assertEqual(handshake["executableExtent"], {"arm64": 424, "x86_64": 433, "riscv64": 416}[isa])
            self.assertEqual([c["function"] for c in handshake["localCalls"]],
                             ["discv5_challenge_find", "discv5_enr_decode", "discv5_equal", "discv5_node_find",
                              "discv5_id_verify", "discv5_copy", "discv5_copy", "discv5_derive_keys",
                              "discv5_message_decrypt", "discv5_session_put", "discv5_node_add",
                              "discv5_handle_message"])
            with self.assertRaisesRegex(ValueError, "joint record"):
                plan(ROOT, isa, handshake=True)
            packet, = (c for c in claimed if c["function"] == "discv5_on_message_packet")
            self.assertEqual([call["function"] for call in packet["localCalls"]],
                             ["discv5_session_find", "discv5_message_decrypt", "discv5_handle_message",
                              "discv5_challenge_find", "discv5_challenge_find", "discv5_challenge_new",
                              "discv5_send_whoareyou"])
            with self.assertRaisesRegex(ValueError, "authenticated message dispatcher"):
                plan(ROOT, isa, on_packet=True)
            _, _, full = plan(ROOT, isa, message=True, reply=True, ping=True, talk=True, nodes=True,
                              pack=True, requests=True, lookup=True, request_end=True, on_nodes=True,
                              on_findnode=True, on_pong=True, dispatch=True, on_packet=True, handshake=True)
            self.assertIn(handshake["expectedModule"], full)
            self.assertNotIn(handshake["proofModule"], full)
            for child in ("IDVerify", "DeriveKeys"):
                self.assertIn(f"Equal.Discv5{child}{isa.upper()}", full)
                self.assertNotIn(f"Requirements.Discv5{child}{isa.upper()}", full)
            self.assertIn(packet["expectedModule"], full)
            self.assertNotIn(packet["proofModule"], full)
            for name in ("MessageDecrypt", "ChallengeNew", "SendWhoareyou", "HandleMessage"):
                self.assertIn(f"Equal.Discv5{name}{isa.upper()}", full)
            self.assertIn(dispatch["expectedModule"], full)
            _, _, dispatcher_only = plan(ROOT, isa, message=True, reply=True, ping=True, talk=True,
                                         nodes=True, pack=True, requests=True, lookup=True, request_end=True,
                                         on_nodes=True, on_findnode=True, on_pong=True, dispatch=True)
            self.assertIn(dispatch["expectedModule"], dispatcher_only)
            self.assertNotIn(dispatch["proofModule"], dispatcher_only)
            self.assertNotIn(packet["expectedModule"], dispatcher_only)
            for name in ("Ping", "Pong", "FindNode", "Nodes", "TalkReq"):
                self.assertIn(f"Equal.Discv5On{name}{isa.upper()}", full)
            with self.assertRaises(ValueError):
                plan(ROOT, isa, on_nodes=True)
            native, _, graph = plan(ROOT, isa, message=True, requests=True, lookup=True,
                                    request_end=True, on_nodes=True)
            self.assertIn(receive["expectedModule"], graph)
            self.assertIn(record["proofModule"], graph)
            self.assertIn("Proofs.Discv5ItemUIntEthLib", graph)
            self.assertNotIn(f"Equal.Discv5Hash{isa.upper()}", native)
            self.assertFalse(any(name.startswith("Proofs.Discv5IDVerify") for name in native))
            self.assertIn(f"Equal.Discv5RequestEnd{isa.upper()}", graph)
            self.assertIn(f"Equal.Discv5ItemUInt{isa.upper()}", native)
            self.assertNotIn(record, check["owned_claims"](registered, isa))
            self.assertEqual([c["function"] for c in record["localCalls"]],
                             ["discv5_copy", "discv5_enr_decode", "discv5_enr_endpoint", "discv5_log_distance",
                              "discv5_equal", "discv5_copy", "discv5_copy", "discv5_candidate_find",
                              "discv5_emit_found", "discv5_candidate_insert", "discv5_node_add"])
            self.assertNotIn(caller, check["owned_claims"](registered, isa))
            scoped = check["scoped_claims"](registered, scope)
            self.assertTrue(all(c["isa"] == isa for c in scoped))
            self.assertEqual([c["function"] for c in caller["localCalls"]],
                             ["discv5_copy", "discv5_enr_decode", "discv5_node_add"])
            for name in ("discv5_nodes_record", "discv5_request_end", "discv5_enr_decode",
                         "discv5_node_add", "discv5_hash", "discv5_copy",
                         "discv5_candidate_find", "discv5_candidate_insert", "discv5_emit_found",
                         "discv5_action", "discv5_closer"):
                with self.assertRaises(ValueError):
                    check["proof_order"]([c for c in scoped if c["function"] != name])
            with patch("subprocess.check_output", return_value=""), patch("subprocess.run") as run:
                check["build_expected"](ROOT, scoped)
            self.assertNotIn(f"+{caller['expectedModule']}:olean", run.call_args.args[0])
            self.assertNotIn(f"+{record['expectedModule']}:olean", run.call_args.args[0])
            self.assertIn(f"+Proofs.Discv5NodesRecord{isa.upper()}Prelude:olean", run.call_args.args[0])
            self.assertIn(f"+Equal.Discv5NodeAdd{isa.upper()}:olean", run.call_args.args[0])

    def test_decoder_batch_obeys_imports_and_propagates_failure(self):
        run = check["IMPORTED"]["build_decoder_batch"]
        imports = {"a": ["external"], "b": ["a"], "c": ["a"], "d": ["b", "c"]}
        done = []

        def compile_one(name):
            self.assertTrue(set(imports[name]).intersection(imports).issubset(done))
            done.append(name)

        run(list(imports), imports, compile_one)
        self.assertCountEqual(done, imports.keys())
        done.clear()

        def broken(name):
            if name == "b":
                raise RuntimeError("proof failed")
            compile_one(name)

        with self.assertRaisesRegex(RuntimeError, "proof failed"):
            run(list(imports), imports, broken)
        self.assertNotIn("d", done)

    def test_enr_pinned_rlp_dependencies(self):
        args = SimpleNamespace(trusted=Path.cwd(), candidate=ROOT, revision="HEAD", commit="HEAD")
        source = check["IMPORTED"]["rlp_source"](args.trusted, "RlpReference.Types")
        source.parent.mkdir(parents=True)
        source.touch()
        local = args.trusted / "lean/Reference/Discv5ENRDecode.lean"
        local.parent.mkdir(parents=True)
        local.touch()
        validate = check["check_pinned_dependencies"]
        with patch("subprocess.run"):
            for proof in ("Equal.Discv5ENRDecodeARM64", "Equal.Discv5ENRDecodeX86_64",
                          "Equal.Discv5ENRDecodeRISCV64"):
                deps = f"DEPENDENCY {proof}\nDEPENDENCY Reference.Discv5ENRDecode\nDEPENDENCY RlpReference.Types"
                validate(args, deps, {proof})
                with self.assertRaisesRegex(ValueError, "unexpected RLP"):
                    validate(args, deps + "Missing", {proof})
            with self.assertRaisesRegex(ValueError, "unexpected RLP"):
                validate(args, "DEPENDENCY RlpReference.Types", {"Equal.Discv5LoadBEX86_64"})

    def test_enr_x86_exact_scope_and_imports(self):
        registered = check["read_claims"](ROOT)
        claim, = [c for c in check["owned_claims"](registered, "enr-decode-x86_64") if c["function"] == "discv5_enr_decode"]
        self.assertEqual(check["claim_key"](claim), ("discv5_enr_decode", "x86_64", None))
        self.assertNotIn(claim, check["owned_claims"](registered, "x86_64"))
        scoped = check["scoped_claims"](registered, "enr-decode-x86_64")
        self.assertTrue(all(c["isa"] == "x86_64" for c in scoped))
        self.assertEqual({c["function"] for c in scoped},
                         {"discv5_enr_decode", "discv5_load_be", "discv5_zero", "discv5_copy",
                          "discv5_on_handshake", "discv5_id_verify", "discv5_derive_keys", "discv5_session_put",
                          "discv5_on_message_packet", "discv5_message_decrypt", "discv5_challenge_new",
                          "discv5_challenge_find", "discv5_send_whoareyou",
                          "discv5_handle_message", "discv5_reqid_out", "discv5_rlp_bytes", "discv5_nodes_pack",
                          "discv5_on_findnode", "discv5_on_pong", "discv5_nodes_send", "discv5_reply",
                          "discv5_on_ping", "discv5_result_record", "discv5_on_talkreq",
                          "discv5_on_nodes", "discv5_lookup_distances", "discv5_session_find", "discv5_store_be",
                          "discv5_request_message", "discv5_msg_field", "discv5_node_remove", "discv5_rlp_uint",
                          "discv5_msg_finish", "discv5_lookup_advance", "discv5_request_start", "discv5_send_message",
                          "discv5_random", "discv5_request_match", "discv5_emit_done", "discv5_request_end",
                          "discv5_packet_encode", "discv5_send_packet", "discv5_item_uint",
                          "discv5_rlp_header", "discv5_hash", "discv5_on_add_node", "discv5_node_add",
                          "discv5_nodes_record", "discv5_candidate_find", "discv5_candidate_insert",
                          "discv5_emit_found", "discv5_action", "discv5_closer",
                          "discv5_enr_endpoint", "discv5_equal", "discv5_node_find", "discv5_ip_fits",
                          "discv5_bucket", "discv5_node_count", "discv5_ip_lan", "discv5_prefix_equal",
                          "discv5_log_distance"})
        spec = check["imported_call"](claim)
        leaves = check["IMPORTED"]["import_leaves"](spec)
        self.assertEqual([item["offset"] for item in leaves], [104, 954, 1134])
        for bad in ({"localCalls": claim["localCalls"][:-1]}, {"executableExtent": 1184},
                    {"importedCall": dict(spec, calls=leaves[:-1])},
                    {"importedCall": dict(spec, calls=[dict(leaves[0], offset=105), *leaves[1:]])}):
            with self.assertRaises(ValueError):
                check["imported_call"]({**claim, **bad})
        with patch("subprocess.check_output", return_value=""), patch("subprocess.run") as run:
            check["build_expected"](ROOT, scoped)
        for name in ("X86.Effects", "EthLib.Networking.Enr.Address", "EthLib.Networking.Enr.Record"):
            self.assertIn(f"+{name}:olean", run.call_args.args[0])

    def test_enr_riscv64_exact_scope_and_imports(self):
        registered = check["read_claims"](ROOT)
        claim, = [c for c in check["owned_claims"](registered, "enr-decode-riscv64") if c["function"] == "discv5_enr_decode"]
        self.assertEqual(check["claim_key"](claim), ("discv5_enr_decode", "riscv64", None))
        self.assertNotIn(claim, check["owned_claims"](registered, "riscv64"))
        scoped = check["scoped_claims"](registered, "enr-decode-riscv64")
        self.assertTrue(all(c["isa"] == "riscv64" for c in scoped))
        self.assertEqual({c["function"] for c in scoped},
                         {"discv5_enr_decode", "discv5_load_be", "discv5_zero", "discv5_copy",
                          "discv5_on_handshake", "discv5_id_verify", "discv5_derive_keys", "discv5_session_put",
                          "discv5_on_message_packet", "discv5_message_decrypt", "discv5_challenge_new",
                          "discv5_challenge_find", "discv5_send_whoareyou",
                          "discv5_handle_message", "discv5_reqid_out", "discv5_rlp_bytes", "discv5_nodes_pack",
                          "discv5_on_findnode", "discv5_on_pong", "discv5_nodes_send", "discv5_reply",
                          "discv5_on_ping", "discv5_result_record", "discv5_on_talkreq",
                          "discv5_on_nodes", "discv5_lookup_distances", "discv5_session_find", "discv5_store_be",
                          "discv5_request_message", "discv5_msg_field", "discv5_node_remove", "discv5_rlp_uint",
                          "discv5_msg_finish", "discv5_lookup_advance", "discv5_request_start", "discv5_send_message",
                          "discv5_random", "discv5_request_match", "discv5_emit_done", "discv5_request_end",
                          "discv5_packet_encode", "discv5_send_packet", "discv5_item_uint",
                          "discv5_rlp_header", "discv5_hash", "discv5_on_add_node", "discv5_node_add",
                          "discv5_nodes_record", "discv5_candidate_find", "discv5_candidate_insert",
                          "discv5_emit_found", "discv5_action", "discv5_closer",
                          "discv5_enr_endpoint", "discv5_equal", "discv5_node_find", "discv5_ip_fits",
                          "discv5_bucket", "discv5_node_count", "discv5_ip_lan", "discv5_prefix_equal",
                          "discv5_log_distance"})
        spec = check["imported_call"](claim)
        leaves = check["IMPORTED"]["import_leaves"](spec)
        self.assertEqual([item["offset"] for item in leaves], [98, 854, 986])
        for bad in ({"localCalls": claim["localCalls"][:-1]}, {"executableExtent": 1096},
                    {"importedCall": dict(spec, calls=leaves[:-1])},
                    {"importedCall": dict(spec, calls=[dict(leaves[0], offset=102), *leaves[1:]])}):
            with self.assertRaises(ValueError):
                check["imported_call"]({**claim, **bad})
        with patch("subprocess.check_output", return_value=""), patch("subprocess.run") as run:
            check["build_expected"](ROOT, scoped)
        for name in ("EthLib.Networking.Enr.Address", "EthLib.Networking.Enr.Record"):
            self.assertIn(f"+{name}:olean", run.call_args.args[0])

    def test_results_depends_on_every_job(self):
        os.chdir(ROOT)
        needs = panels["needs_of"]()
        self.assertEqual(set(needs["results"]), set(needs) - {"results"})

    def test_ci_panel_without_api(self):
        os.chdir(ROOT)
        needs = {name: {"result": "success"} for name in panels["needs_of"]() if name != "results"}
        env = {"CI_JOB_RESULTS": json.dumps(needs), "GITHUB_SHA": "a" * 40, "GITHUB_RUN_ID": "42",
               "GITHUB_SERVER_URL": "https://github.com", "GITHUB_REPOSITORY": "org/example"}
        with patch.dict(os.environ, env):
            run, jobs = panels["from_needs"]()
            self.assertTrue(run["html_url"].endswith("/actions/runs/42"))
            for theme in panels["THEMES"].values():
                for flag, verdict in (("true", "failed"), ("", "passed")):
                    os.environ["CI_INVALID_RECEIPT"] = flag
                    svg, alt = panels["ci"]("example", run, jobs, theme)
                    ET.fromstring(svg)
                    self.assertIn("grouped jobs without timings", svg)
                    self.assertIn(verdict, alt)

    def test_ci_panel_keeps_each_proof_job(self):
        os.chdir(ROOT)
        jobs = [{"name": f"equal-check ({scope})", "status": "completed", "conclusion": "success",
                 "started_at": "2026-12-01T00:00:00Z", "completed_at": "2026-12-01T00:00:10Z"}
                for scope in check["EQUAL_SCOPES"]]
        jobs.append({**jobs[0], "name": "riscv-provider"})
        jobs[0]["conclusion"] = "failure"
        _, groups, _ = panels["ci_rows"](jobs)
        rows = dict(groups)["Proofs"]
        self.assertEqual(len({r["label"] for r in rows}), len(jobs))
        self.assertEqual(sum(r["state"] == "failure" for r in rows), 1)
        self.assertTrue(all(r["time"] == "10s" for r in rows))

    _CACHED_IMP_MAP = None

    @classmethod
    def _lean_imp_map(cls):
        if cls._CACHED_IMP_MAP is None:
            import re as _re
            import subprocess as _sp
            tracked = _sp.check_output(["git", "-C", str(ROOT), "ls-files", "lean/"], text=True).splitlines()
            imp = {}
            for rel_str in tracked:
                if not rel_str.endswith(".lean"):
                    continue
                p = ROOT / rel_str
                if p.is_file():
                    mod = ".".join(Path(rel_str).relative_to("lean").with_suffix("").parts)
                    imp[mod] = _re.findall(r"^(?:public )?import ([a-zA-Z0-9_.]+)$", p.read_text(), _re.MULTILINE)
            cls._CACHED_IMP_MAP = imp
        return cls._CACHED_IMP_MAP

    def test_load_only_proofs_cover_all_transitive_equal_imports(self):
        claims = check["read_claims"](ROOT)
        imp_map = self._lean_imp_map()
        memo = {}

        def equal_closure(mod, visiting=()):
            res = memo.get(mod)
            if res is not None:
                return res
            if mod in visiting:
                return frozenset()
            acc = {mod} if mod.startswith("Equal.") else set()
            nv = (*visiting, mod)
            for d in imp_map.get(mod, ()):
                acc.update(equal_closure(d, nv))
            out = frozenset(acc)
            memo[mod] = out
            return out

        for scope in check["EQUAL_SCOPES"]:
            owned = check["owned_claims"](claims, scope)
            for claim, deps in check["proof_order"](check["scoped_claims"](claims, scope)):
                if claim not in owned:
                    continue
                allowed = {claim["proofModule"]} | {d["proofModule"] for d in deps}
                needed = set()
                for root_mod in (claim["proofModule"], claim["expectedModule"], *claim.get("supportModules", ())):
                    needed.update(equal_closure(root_mod))
                self.assertEqual(needed - allowed, set(), f"{scope}: {claim['function']} ({claim['isa']})")

    def test_encode_plan_preserves_transitive_graph_dependencies(self):
        from graphlib import TopologicalSorter
        imp_map = dict(self._lean_imp_map())
        imp_map["ImportedProofs.Discv5HashX86_64.ObservationCompatibility"] = [
            "Proofs.Discv5IDVerifyX86DecoderBridge"
        ]
        plan = check["IMPORTED"]["encode_plan"]
        for isa in ("arm64", "x86_64", "riscv64"):
            _, _, graph = plan(ROOT, isa, message=True, reply=True, ping=True, talk=True, nodes=True,
                               pack=True, requests=True, lookup=True, lookup_start=True, request_end=True,
                               on_nodes=True, on_findnode=True, on_pong=True, timers=True, dispatch=True,
                               on_packet=True, handshake=True)
            gset = set(graph)
            TopologicalSorter({m: gset.intersection(deps) for m, deps in graph.items()}).prepare()
            sched_memo = {}

            def sched_deps(mod):
                res = sched_memo.get(mod)
                if res is not None:
                    return res
                acc = set()
                for d in graph[mod]:
                    if d in gset:
                        acc.add(d)
                        acc.update(sched_deps(d))
                out = frozenset(acc)
                sched_memo[mod] = out
                return out

            true_memo = {}

            def true_gdeps(mod, visiting=()):
                res = true_memo.get(mod)
                if res is not None:
                    return res
                if mod in visiting:
                    return frozenset()
                acc = set()
                nv = (*visiting, mod)
                for d in imp_map.get(mod, ()):
                    if d in gset:
                        acc.add(d)
                    acc.update(true_gdeps(d, nv))
                out = frozenset(acc)
                true_memo[mod] = out
                return out

            for mod in gset:
                self.assertEqual((true_gdeps(mod) - {mod}) - sched_deps(mod), set(), f"{isa}: {mod}")

    def test_identity_overlay_handoff_and_step_requirements(self):
        source = (ROOT / "tests/runner/check_imported_equal.py").read_text()
        self.assertEqual(
            source.count('for req in ("IDSign", "RecordBuild", "RecordChange", "Init", "OnWhoareyou", "OnDatagram", "Step"):'),
            2,
        )
        handoff = check["overlay_handoff"]
        args = SimpleNamespace(scope="id-verify-riscv64", revision="1" * 40, riscv_source=None,
                               stage_overlay=Path("overlay.tar.zst"), restore_overlay=None)
        self.assertEqual(handoff(args), ((args.stage_overlay, args.revision, "riscv64"), None))
        args.restore_overlay = ("overlay.tar.zst", "c" * 64)
        with self.assertRaisesRegex(ValueError, "same job"):
            handoff(args)
        args.stage_overlay = None
        self.assertEqual(handoff(args), (None, (Path("overlay.tar.zst").resolve(), args.revision, "riscv64", "c" * 64)))
        for enr_scope, enr_isa in (("enr-decode", "arm64"), ("enr-decode-x86_64", "x86_64"), ("enr-decode-riscv64", "riscv64")):
            args.scope = enr_scope
            self.assertEqual(handoff(args), (None, (Path("overlay.tar.zst").resolve(), args.revision, enr_isa, "c" * 64)))
        for bad_scope in ("arm64", "x86_64", "riscv64", "packet-encode-arm64", "all"):
            args.scope = bad_scope
            with self.assertRaisesRegex(ValueError, "identity"):
                handoff(args)
        mixed = Path("mixed")
        inherited = Path("inherited")
        (inherited / "Requirements").mkdir(parents=True)
        orig_file = inherited / "Requirements/Discv5StepARM64.olean"
        orig_file.write_bytes(b"inherited-bytes")
        (mixed / "Requirements").mkdir(parents=True)
        os.link(orig_file, mixed / "Requirements/Discv5StepARM64.olean")
        modules = {"Requirements.Discv5StepARM64": (Path("src.lean"), Path("Requirements/Discv5StepARM64.lean"))}
        archive = Path("overlay.tar.zst")
        archive.write_bytes(b"archive-bytes")
        digest = check["IMPORTED"]["identity_overlay_digest"](archive, "review", "arm64", modules)
        self.assertNotEqual(check["IMPORTED"]["identity_overlay_digest"](archive, "other", "arm64", modules), digest)

        def fake_unpack(cmd, cwd=None, check=None):
            target = Path(cwd) / "Requirements/Discv5StepARM64.olean"
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(b"overlay-bytes")

        with patch("subprocess.run", side_effect=fake_unpack):
            check["IMPORTED"]["restore_identity_overlay"](mixed, modules, archive, "review", "arm64", digest)
        self.assertEqual(orig_file.read_bytes(), b"inherited-bytes")
        self.assertEqual((mixed / "Requirements/Discv5StepARM64.olean").read_bytes(), b"overlay-bytes")
        workflow = (ROOT / check["WORKFLOW"]).read_text()
        needs = panels["needs_of"](ROOT / check["WORKFLOW"])
        for provider, expected, consumer in (
            ("arm64-provider", "arm64-expected", "arm64-identity"),
            ("x86-provider", "x86-expected", "x86-identity"),
            ("riscv-provider", "riscv-expected", "riscv-identity"),
            ("arm64-enr-provider", "arm64-expected", "arm64-enr"),
            ("x86-enr-provider", "x86-expected", "x86-enr"),
            ("riscv-enr-provider", "riscv-expected", "riscv-enr"),
        ):
            self.assertIn(expected, needs[provider])
            self.assertIn(provider, needs[consumer])
            self.assertIn(f"needs.{provider}.outputs.overlay-digest", workflow)


if __name__ == "__main__":
    unittest.main()
