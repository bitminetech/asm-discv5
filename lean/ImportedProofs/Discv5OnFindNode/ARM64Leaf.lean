import ImportedProofs.Discv5OnFindNode.ARM64Item
import ImportedProofs.Discv5OnFindNode.ARM64Distance
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

theorem field_abi {d : Query} {xs} (checked : Equal Discv5.Requirements.MsgField.ARM64.requirements)
    (entry : Discv5.Requirements.MsgField.ARM64.Entry s (shape d)) (run : Discv5.Requirements.MsgField.ARM64.Completed s t xs) :
    Returned s t ∧ t.mem = s.mem := by
  obtain ⟨pc,h,sp⟩ := checked.abi s (shape d) t xs entry run
  have vv := congrArg State.vregs h.ambientEq
  have fp := congrArg State.fpsr h.ambientEq
  have tp := congrArg State.tpidrEl0 h.ambientEq
  have mm := congrArg State.mem h.ambientEq
  have regs (r : BitVec 5) (hi : 18 ≤ r.toNat) (lo : r.toNat ≤ 30) :
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    have cases' : r = 18#5 ∨ r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨ r = 30#5 := by
      revert lo hi r
      decide
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.registers 18 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide)
    · exact h.registers 19 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide)
    · exact h.registers 20 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide)
    · exact h.registers 21 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide)
    · exact h.registers 22 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide)
    · exact h.registers 23 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide)
    · exact h.registers 24 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide)
    · exact h.registers 25 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide)
    · exact h.registers 26 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide)
    · exact h.registers 27 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide)
    · exact h.registers 28 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide)
    · exact h.registers 29 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide)
    · exact h.registers 30 (by unfold Discv5.Model.MsgField.ARM64.clobbered; decide)
  have live := (congrArg State.status h.ambientEq).trans entry.live
  exact ⟨⟨pc,sp,live,fun r hi lo => regs r (by omega) lo,
    Prod.ext vv (Prod.ext fp (Prod.ext tp (regs 18 (by decide) (by decide))))⟩,mm⟩

theorem item_abi {xs} (checked : Equal ItemUInt.ARM64.requirements)
    (entry : ItemUInt.ARM64.Entry s)
    (run : ItemUInt.ARM64.Completed s t xs) :
    Returned s t ∧ t.mem = s.mem := by
  obtain ⟨pc,sp,live,h⟩ := checked.abi s t xs entry run
  have vv := congrArg State.vregs h.ambient
  have fp := congrArg State.fpsr h.ambient
  have tp := congrArg State.tpidrEl0 h.ambient
  have mm := congrArg State.mem h.ambient
  have regs (r : BitVec 5) (hi : 18 ≤ r.toNat) (lo : r.toNat ≤ 30) :
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    have cases' : r = 18#5 ∨ r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨ r = 30#5 := by
      revert lo hi r
      decide
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.registers 18 (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 19 (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 20 (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 21 (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 22 (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 23 (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 24 (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 25 (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 26 (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 27 (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 28 (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 29 (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 30 (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨pc,sp,live,fun r hi lo => regs r (by omega) lo,
    Prod.ext vv (Prod.ext fp (Prod.ext tp (regs 18 (by decide) (by decide))))⟩,mm⟩

theorem distance_abi {xs} (checked : Equal LogDistance.ARM64.requirements)
    (entry : LogDistance.ARM64.Entry s) (run : LogDistance.ARM64.Completed s t xs) :
    Returned s t ∧ t.mem = s.mem := by
  obtain ⟨pc,sp,live,h⟩ := checked.abi s t xs entry run
  have vv := congrArg State.vregs h.ambient
  have fp := congrArg State.fpsr h.ambient
  have tp := congrArg State.tpidrEl0 h.ambient
  have mm := congrArg State.mem h.ambient
  have regs (r : BitVec 5) (hi : 18 ≤ r.toNat) (lo : r.toNat ≤ 30) :
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    have cases' : r = 18#5 ∨ r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨ r = 30#5 := by
      revert lo hi r
      decide
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.registers 18 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 19 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 20 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 21 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 22 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 23 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 24 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 25 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 26 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 27 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 28 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 29 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h.registers 30 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨pc,sp,live,fun r hi lo => regs r (by omega) lo,
    Prod.ext vv (Prod.ext fp (Prod.ext tp (regs 18 (by decide) (by decide))))⟩,mm⟩

end Discv5.OnFindNode.ARM64
