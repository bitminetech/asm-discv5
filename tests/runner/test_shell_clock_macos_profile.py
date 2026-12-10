"""Exact macOS ARM named entropy profile, binding and receipt checks."""
import copy
import hashlib
import importlib.util
from pathlib import Path
import unittest
from unittest.mock import patch
ROOT = Path(__file__).resolve().parent

def load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

check, images, tables = map(load, ("check_equal", "check_equal_images", "tick_tables"))

class MacClockProfileTest(unittest.TestCase):
    def claim(self):
        return {"function":"discv5_shell_clock", "isa":"arm64", "os":"macos",
                "profile":check.SHELL_MACOS_ARM64_RNG, "environment":dict(check.MACOS_ARM64_RNG),
                "localCalls":[{"offset":28,"function":"discv5_shell_now"}]}

    def test_closed_metadata_and_control_transfers(self):
        c=self.claim()
        self.assertEqual(check.system_rng_import(c)["symbol"],"_getentropy")
        for field, value in (("library","other"),("apiAbi","other"),("offset",44)):
            with self.subTest(field=field), self.assertRaises(ValueError):
                check.environment_boundary({**c,"environment":{**c["environment"],field:value}})
        for calls in ([], [{"offset":24,"function":"discv5_shell_now"}], c["localCalls"]+[{"offset":4,"function":"other"}]):
            with self.assertRaises(ValueError): check.shell_calls({**c,"localCalls":calls})
        branch=(0x94000000).to_bytes(4,"little")
        for body in (branch*3, branch+(0xd63f0200).to_bytes(4,"little")):
            with self.assertRaises(ValueError): images.arm64_calls(body,[{"offset":0},{"offset":4}])

    def test_nonlazy_named_binding(self):
        indirect="Indirect symbols for (__DATA_CONST,__got)\n  0x1000  42  _getentropy\n"
        bind="__DATA_CONST __got 0x1000 pointer 0 libSystem _getentropy\n"
        def run(library="libSystem", symbol="_getentropy", lazy=""):
            with patch.object(images.subprocess,"check_output",side_effect=[indirect,bind,lazy,""]):
                images.macos_clock_slot("node",library,symbol,0x1000)
        run()
        for kwargs in ({"library":"other"},{"symbol":"_clock_gettime_nsec_np"},{"lazy":"__DATA_CONST __la_symbol_ptr 0x1000 pointer 0 libSystem _getentropy"}):
            with self.assertRaises(ValueError): run(**kwargs)

    def test_receipt_rejects_wrong_and_swapped_bindings(self):
        c=self.claim(); binding=check.system_rng_import(c); digest="a"*64
        thunk=bytes.fromhex("500000d0101240f900021fd6"); call="de000094"
        ar={"stub":"0x538","symbol":"_getentropy","instruction":"0x1c0","callEncoding":call,"artifactSha256":digest,
            "relocations":[{"address":"0x538","type":"ARM64_RELOC_GOT_LOAD_PAGE21","symbol":"_getentropy"},
                           {"address":"0x53c","type":"ARM64_RELOC_GOT_LOAD_PAGEOFF12","symbol":"_getentropy"}]}
        node={"instruction":"0x1000067d0","stub":"0x100006b48","slot":"0x100010020", "library":"libSystem",
              "symbol":"_getentropy","apiAbi":"aapcs64","artifactSha256":digest,
              "stubSha256":hashlib.sha256(thunk).hexdigest(),"stubEncoding":thunk.hex(),"callEncoding":call}
        record={"archive":{"address":"0x190","sha256":digest,"rngImportRelocations":ar},
                "node":{"address":"0x1000067a0","sha256":digest,"rngImport":node}}
        tables.validate_rng_evidence(c,record,{"archive","node"},binding)
        for field,value in (("library","other"),("symbol","_clock_gettime_nsec_np"),("slot","0x100010018"),
                            ("stub","0x100006b4c"),("callEncoding","00000094"),("artifactSha256","b"*64)):
            changed=copy.deepcopy(record); changed["node"]["rngImport"][field]=value
            with self.subTest(field=field), self.assertRaises(ValueError):
                tables.validate_rng_evidence(c,changed,{"archive","node"},binding)
        for field,value in (("symbol","_clock_gettime_nsec_np"),("stub","0x53c"),("callEncoding","00000094")):
            changed=copy.deepcopy(record); changed["archive"]["rngImportRelocations"][field]=value
            with self.subTest(field=field), self.assertRaises(ValueError):
                tables.validate_rng_evidence(c,changed,{"archive","node"},binding)
        changed=copy.deepcopy(record); changed["archive"]["rngImportRelocations"]["relocations"][1]["symbol"]="_clock_gettime_nsec_np"
        with self.assertRaises(ValueError): tables.validate_rng_evidence(c,changed,{"archive","node"},binding)

if __name__ == "__main__": unittest.main()
