import Proofs.Discv5NodeAddRISCV64Execute
import Proofs.Discv5SetEndpointRISCV64Control

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement jump_link put_replace)
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

def entered (base : Address) (child : Child) (offset : Nat) (s : Machine) : Machine :=
  put (put (put s .nextPC (childPC base child)) .x1 (resumePC base offset)) .PC (childPC base child)

theorem child_aligned {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (child : Child) :
    Sail.BitVec.access (childPC base child) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have low := entry.codeBelow
  have align := entry.alignment
  have range : (childOffset child).toNat ≤ 7664 := by cases child <;> decide
  have even : (childOffset child).toNat % 2 = 0 := by cases child <;> decide
  unfold childPC
  rw [BitVec.toNat_sub_of_le (Nat.le_trans range low)]
  omega

theorem invoke {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (child : Child) (imm : BitVec 21) (op : (siteAt i).scalar = .JAL (imm, .Regidx 1))
    (size : (siteAt i).encoding.width = 4)
    (edge : BitVec.ofNat 64 (siteAt i).offset + imm.signExtend 64 = -(childOffset child)) :
    let u := entered base child (siteAt i).offset t
    NativeStep base t (observed t (sitePC base i) (siteAt i)) u ∧ Frame p s u ∧
      u.regs.get? .PC = some (childPC base child) ∧
      u.regs.get? .x1 = some (resumePC base (siteAt i).offset) ∧ u.mem = t.mem := by
  let ready := put t .nextPC (fallPC base i)
  let resume := resumePC base (siteAt i).offset
  let target := childPC base child
  have prepared := frame.put .nextPC (fallPC base i) rfl
  have pc' : ready.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have continuation : fallPC base i = resume := by
    unfold fallPC sitePC resume resumePC
    rw [size, BitVec.add_assoc, ← BitVec.ofNat_add]
  have fall : ready.regs.get? .nextPC = some resume :=
    (read_put _ _ _).trans (congrArg some continuation)
  have address : sitePC base i + imm.signExtend 64 = target := by
    unfold sitePC target childPC
    rw [BitVec.add_assoc, edge, BitVec.sub_eq_add_neg]
  have effect := jump_link imm (sitePC base i) resume pc' fall
    (address.symm ▸ child_aligned entry child) (entry.platform.profile ready prepared.1.1).1
  rw [address] at effect
  let changed := put (put t .nextPC target) .x1 resume
  have executed : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) changed := by
    rw [op]
    change (Discv5.Bucket.RISCV64.executeScalar (.JAL (imm, .Regidx 1))).run ready = _
    rw [effect]
    unfold changed ready
    rw [put_replace]
  have next : changed.regs.get? .nextPC = some target :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact ⟨retire_at i entry frame pc executed next,
    ((frame.put .nextPC target rfl).put .x1 resume rfl).put .PC target rfl,
    read_put _ _ _, (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _), rfl⟩

private def CallGeometry (j : SiteIndex) : Prop :=
  match childAtOffset (siteAt j).offset with
  | none => True
  | some target => match (siteAt j).scalar with
    | .JAL (imm, .Regidx dst) => dst = 1 ∧ (siteAt j).encoding.width = 4 ∧
      BitVec.ofNat 64 (siteAt j).offset + imm.signExtend 64 = -(childOffset target)
    | _ => False

private instance geometryDecision (j : SiteIndex) : Decidable (CallGeometry j) := by
  unfold CallGeometry
  cases childAtOffset (siteAt j).offset
  · infer_instance
  · cases (siteAt j).scalar <;>
      first | infer_instance | rename_i pair; rcases pair with ⟨imm, ⟨dst⟩⟩; infer_instance

theorem linked_call {i : SiteIndex} {child : Child}
    (link : childAtOffset (siteAt i).offset = some child) : ∃ imm,
      (siteAt i).scalar = .JAL (imm, .Regidx 1) ∧ (siteAt i).encoding.width = 4 ∧
      BitVec.ofNat 64 (siteAt i).offset + imm.signExtend 64 = -(childOffset child) := by
  have checked : ∀ j : SiteIndex, CallGeometry j := by decide +kernel
  have this := checked i
  unfold CallGeometry at this
  rw [link] at this
  cases op : (siteAt i).scalar <;> rw [op] at this <;> try contradiction
  rename_i pair
  rcases pair with ⟨imm, ⟨dst⟩⟩
  rcases this with ⟨rfl, width, address⟩
  exact ⟨imm, rfl, width, address⟩

end Discv5.NodeAdd.RISCV64
