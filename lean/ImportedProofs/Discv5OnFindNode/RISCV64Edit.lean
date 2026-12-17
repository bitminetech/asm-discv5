import ImportedProofs.Discv5OnFindNode.Patch
import ImportedProofs.Discv5OnFindNode.RISCV64Travel
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open SendMessage (Within)
open Crypto.Baseline (Region)

open Discv5.IPLAN.RISCV64 (mapped_octet)
open Discv5.Bucket.RISCV64 (patchWord patch_word_outside)

def Contiguous (p : Placement) (q : Address) :=
  ∀ k < 8, p.physical (q+BitVec.ofNat 64 k) = p.physical q+BitVec.ofNat 64 k

theorem read_patch (p : Placement) (s : Machine) (q w : Word) (map : Contiguous p q) :
    (ramView p (patchWord s (p.physical q) w)).read64 q = w := by
  rw [view_word]
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  let t := patchWord s (p.physical q) w
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet (view p t) q (bit / 8) byteFits)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside, decide_true, Bool.true_and, bitSplit] at octet
  rw [octet]
  change ((t.mem[(p.physical (q + BitVec.ofNat 64 (bit / 8))).toNat]?).getD 0).getLsbD _ = _
  rw [map _ byteFits]
  unfold t
  rw [patch_word_byte _ _ _ _ byteFits]
  simp [BitVec.getLsbD_ushiftRight, inside, bitSplit]

theorem edit (o : Start p base l i d code initial) (w : Word) (k : SiteIndex)
    (area : Within (Region.mk q 8) (temporary l))
    (map : Contiguous p q) {before : Address} (h : Pinned p base l code initial before s) :
    Patch l code q w (ramView p s) (ramView p (storedWord p base k s q w)) ∧
    Pinned p base l code initial (fallPC base k) (storedWord p base k s q w) := by
  have patch : Patch l code q w (ramView p s) (ramView p (storedWord p base k s q w)) := by
    constructor
    · exact read_patch p s q w map
    · intro z hit miss
      have ne : ∀ j < 8, p.physical z ≠ p.physical q + BitVec.ofNat 64 j := by
        intro j hj eq
        have inside := in_word area.1 hj
        have member := (temporary_in o.before.valid).2 _ (area.2 _ inside)
        have data := o.envelope.data (.inr (.inl member))
        have same := o.unique z _ hit data.1 (eq.trans (map j hj).symm)
        exact miss (same.symm ▸ inside)
      exact congrArg (fun b : Option (BitVec 8) => b.getD 0)
        (patch_word_outside (s := s) (value := w) ne)
  have keep := patch.hold o.envelope o.before.valid area
  refine ⟨patch,⟨read_put _ _ _,?_,?_,?_,?_,fun z hit => (keep z hit).trans (h.frame z hit)⟩⟩
  · unfold storedWord
    rw [read_put_other _ _ _ _ (by decide)]
    change (put s .nextPC (fallPC base k)).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide),h.sp]
  · unfold storedWord
    rw [read_put_other _ _ _ _ (by decide)]
    change (put s .nextPC (fallPC base k)).regs.get? .x26 = _
    rw [read_put_other _ _ _ _ (by decide),h.work]
  · unfold storedWord fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change fixedRegs (put s .nextPC (fallPC base k)) = _
    unfold fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact h.fixed
  · unfold storedWord
    exact ((h.live.putReg .nextPC (fallPC base k)).same rfl).putReg _ _

end Discv5.OnFindNode.RISCV64
