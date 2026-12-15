import ImportedProofs.Discv5ENRDecode.RISCV64.PointBytes

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell entry_read64_cells caller_region_read)
open Rlp.Reference (Record recordAt)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}
  {peers : List (Option (PeerWrite layout ram))} {groups : List (List Access)}

def childSpace (s : CPU) := regionSlice (stackBuffer s) 0 1936
def authSpace (s : CPU) : Region := ⟨s.reg 11, 480⟩
def idSpace (s : CPU) : Region := ⟨s.reg 12, 32⟩

def AuthFrame (s u v : CPU) : Prop :=
  ∀ a, ¬(childSpace s).Contains a → ¬(authSpace s).Contains a → ¬(idSpace s).Contains a →
    v.mem.cells a = u.mem.cells a

theorem AuthFrame.trans (a : AuthFrame s u v) (b : AuthFrame s v t) : AuthFrame s u t :=
  fun p x y z => (b p x y z).trans (a p x y z)

theorem Buffers.children (b : Buffers s input size) :
    ∀ a, (childSpace s).Contains a → (stackBuffer s).Contains a :=
  regionSlice_inside _ 0 1936 b.stack.valid (by change 0 + 1936 ≤ 2064; decide)

theorem Buffers.auth (b : Buffers s input size) (enough : 10240 ≤ size) :
    ∀ a, (authSpace s).Contains a → (scratchBuffer s size).Contains a := by
  have same : authSpace s = regionSlice (scratchBuffer s size) 0 480 := by
    simp [authSpace, regionSlice, scratchBuffer]
  rw [same]
  exact regionSlice_inside _ 0 480 b.scratch.valid (by change 0 + 480 ≤ size; omega)

theorem Buffers.identifier (b : Buffers s input size) :
    ∀ a, (idSpace s).Contains a → (outputBuffer s).Contains a := by
  have same : idSpace s = regionSlice (outputBuffer s) 0 32 := by simp [idSpace, regionSlice, outputBuffer]
  rw [same]
  exact regionSlice_inside _ 0 32 b.output.valid (by change 0 + 32 ≤ 3208; decide)

theorem AuthFrame.protected (h : AuthFrame s u v) (b : Buffers s input size) (enough : 10240 ≤ size)
    (f : Frozen s u) : Frozen s v :=
  fun a away => (h a (fun hit => away (b.stack.writes _ (b.children a hit)))
    (fun hit => away (b.scratch.writes _ (b.auth enough a hit)))
    (fun hit => away (b.output.writes _ (b.identifier a hit)))).trans (f _ away)

theorem AuthFrame.localCell (h : AuthFrame s u v) (b : Buffers s input size) (enough : 10240 ≤ size)
    (d : Nat) (fit : d + 8 ≤ 128) (j : Nat) (small : j < 8) :
    v.mem.cells (frameBase s + BitVec.ofNat 64 d + BitVec.ofNat 64 j) =
      u.mem.cells (frameBase s + BitVec.ofNat 64 d + BitVec.ofNat 64 j) := by
  rw [← local_base]
  have hit := caller_region_contains_offset _ (b.local_valid fit) j small
  have inside := b.local_inside fit _ hit
  apply h
  · exact fun bad => regionSlices_disjoint _ 0 1936 (1936+d) 8 b.stack.valid (by omega)
      (by change _ ≤ 2064; omega) _ ⟨bad,hit⟩
  · exact fun bad => b.scratchStack _ ⟨b.auth enough _ bad,inside⟩
  · exact fun bad => b.outputStack _ ⟨b.identifier _ bad,inside⟩

theorem AuthFrame.row (h : AuthFrame s u v) (b : Buffers s input size) (enough : 10240 ≤ size) :
    signatureRow s v.mem = signatureRow s u.mem :=
  entry_read64_cells _ _ _ (h.localCell b enough 120 (by decide))

theorem AuthFrame.fields (h : AuthFrame s u v) (b : Buffers s input size) (enough : 10240 ≤ size) :
    Held s u.mem v.mem 32 3176 := by
  intro d low high
  have hit : (outputBuffer s).Contains (fieldPtr s d) :=
    caller_region_contains_offset _ b.output.valid d (by change d < 3208; omega)
  apply h
  · exact fun bad => b.outputStack _ ⟨hit, b.children _ bad⟩
  · exact fun bad => b.scratchOutput _ ⟨b.auth enough _ bad, hit⟩
  · have sep := regionSlices_disjoint _ 0 32 d 1 b.output.valid low (by change _ ≤ 3208; omega)
    have cell := caller_region_contains_offset _ (regionSlice_valid _ d 1 b.output.valid
      (by change _ ≤ 3208; omega)) 0 (by change 0 < 1; decide)
    have id : regionSlice (outputBuffer s) 0 32 = idSpace s := by simp [regionSlice, outputBuffer, idSpace]
    rw [id] at sep
    simp only [BitVec.add_zero] at cell
    exact fun bad => sep _ ⟨bad, cell⟩

end Discv5.ENRDecode.RISCV64
