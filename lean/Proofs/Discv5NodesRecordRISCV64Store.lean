import Proofs.Discv5NodesRecordStore
import Proofs.Discv5NodesRecordRISCV64Large
import Proofs.Discv5OnAddNodeRISCV64Readback

namespace Discv5.NodesRecord.RISCV64
open Discv5.OnAddNode.RISCV64 (load64)
open Discv5.OnAddNode (store_apart)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (patchWord patch_word_outside)
open Discv5.IPLAN.RISCV64 (mapped_octet)

def Contiguous (p : Placement) (a : Address) : Prop :=
  ∀ i < 8, p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i

theorem patched_word (p : Placement) (s : Machine) (a x : Address) (cont : Contiguous p a) :
    mappedBytes (view p (patchWord s (p.physical a) x)) a 8 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit fit
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet (view p (patchWord s (p.physical a) x)) a (bit / 8) byteFits)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside, decide_true, Bool.true_and, bitSplit] at octet
  rw [octet]
  change (((patchWord s (p.physical a) x).mem[(p.physical (a + BitVec.ofNat 64 (bit / 8))).toNat]?).getD 0).getLsbD _ = _
  rw [cont _ byteFits,patch_word_byte _ _ _ _ byteFits]
  simp [BitVec.getLsbD_ushiftRight,inside,bitSplit]

theorem store_effect {l : Layout} (v : l.Valid) (p : Placement) (s : Machine)
    (off : Nat) (fit : off+8 ≤ 24) (x : Address)
    (cont : Contiguous p (l.record.base + BitVec.ofNat 64 off))
    (distinct : ∀ a b, l.record.Contains a → l.record.Contains b → p.physical a = p.physical b → a = b) :
    let t := patchWord s (p.physical (l.record.base + BitVec.ofNat 64 off)) x
    Stored l (view p s).byteAt (view p t).byteAt off x ∧
    ∀ physical, (∀ a, l.record.Contains a → physical ≠ p.physical a) →
      t.mem[physical.toNat]? = s.mem[physical.toNat]? := by
  intro t
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (load64 (view p t) l.record.base off).symm.trans (patched_word p s _ x cont)
  · intro j bound apart
    let addr := l.record.base + BitVec.ofNat 64 j
    have same : t.mem[(p.physical addr).toNat]? = s.mem[(p.physical addr).toNat]? := by
      apply patch_word_outside
      intro i hi eq
      rw [← cont i hi] at eq
      exact store_apart fit hi bound apart
        (distinct _ _ (record_byte v bound) (store_inside v fit hi) eq)
    exact congrArg (fun o : Option (BitVec 8) => o.getD 0) same
  · intro physical outside
    apply patch_word_outside
    intro i hi
    rw [← cont i hi]
    exact outside _ (store_inside v fit hi)

end Discv5.NodesRecord.RISCV64
