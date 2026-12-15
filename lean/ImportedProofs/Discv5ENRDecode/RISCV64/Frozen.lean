import ImportedProofs.Discv5ENRDecode.RISCV64.FieldEnter

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000



open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}


variable {value key : Record} {site n : Nat} {t : CPU}

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out mid : RegisterMachine}
  {src dst : Addr} {peers left right : List (Option (PeerWrite layout ram))}
  {p q : Plan}

def Frozen (s u : CPU) : Prop :=
  ∀ a, (s.mem.canWrite a 1 ≠ true) → u.mem.cells a = s.mem.cells a

theorem Parsed.frozen (p : Parsed linked s input size u) (call : AtZero linked s (zeroStart linked s)) :
    Frozen s u := by
  intro a away
  have b := p.buffers
  exact (p.kept _ (fun h => away (b.scratch.writes _ h))).trans
    ((zero_outside call (fun h => away (b.output.writes _ h))).trans
      (b.saved_outside (fun h => away (b.stack.writes _ h))))

theorem Frozen.same (f : Frozen s u) (mem : v.mem = u.mem) : Frozen s v := by
  intro a h; rw [mem]; exact f a h

theorem Frozen.local_store (f : Frozen s u) (b : Buffers s input size)
    (d : Nat) (fit : d + 8 ≤ 128) (x : Addr)
    (mem : v.mem = u.mem.write64 (frameBase s + BitVec.ofNat 64 d) x) : Frozen s v := by
  intro a away
  rw [mem, b.local_outside fit _ _ _ (fun h => away (b.stack.writes _ h))]
  exact f a away

theorem Frozen.output (f : Frozen s u) (b : Buffers s input size) (kept : WritesOutput s u v) :
    Frozen s v :=
  fun _ away => (kept _ (fun h => away (b.output.writes _ h))).trans (f _ away)

theorem Frozen.executable (f : Frozen s u) (a : Addr) (exec : (s.mem.perm a).x = true) :
    u.mem.read8 a = s.mem.read8 a := by
  exact Crypto.ARM64.Imported.read8_of_cell _ (f _ fun w => write_excludes_exec _ w exec)

structure KeyImage (linked : LinkedImage) (s : CPU) : Prop where
  keys : Literals linked s
  readonly : ∀ a, (keyRegion linked).Contains a → s.mem.canWrite a 1 ≠ true

theorem Frozen.keys (f : Frozen s u) (image : KeyImage linked s) : Literals linked u := by
  have stable := fun a h => f a (image.readonly a h)
  refine ⟨⟨image.keys.area.valid, ?_⟩, ?_⟩
  · intro a h
    rw [(cells_permit _ _ (stable a h)).1]; exact image.keys.area.reads _ h
  · intro i hi
    have h := Crypto.ARM64.Imported.caller_region_contains_offset _ image.keys.area.valid i hi
    exact (Crypto.ARM64.Imported.read8_of_cell _ (stable _ h)).trans (image.keys.bytes i hi)

end Discv5.ENRDecode.RISCV64
