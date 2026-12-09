import Proofs.Discv5SendPacketRISCV64Prepare
import Proofs.Discv5BucketRISCV64Adjust

namespace Discv5.SendPacket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement put_replace)

def entered (s : Machine) (target resume : Address) : Machine :=
  put (put (put s .nextPC target) .x1 resume) .PC target

theorem jump_link {s : Machine} (imm : BitVec 21) (pc fall : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some fall)
    (aligned : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeScalar (.JAL (imm, .Regidx 1))).run s =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + imm.signExtend 64)) .x1 fall) := by
  have jump := permit_jump s (pc + imm.signExtend 64) aligned compressed
  simp only [executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar, execute_JAL,
    get_next_pc, run_bind, run_read s .nextPC fall atNext, run_read s .PC pc atPC,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, jump]
  rfl

theorem jump_at {p : Placement} {initial s : Machine} {actual : Nat} {base : Address} {i : Fin 50}
    (entry : Entry p actual initial base) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (sitePC base i))
    (imm : BitVec 21) (op : (siteAt i).scalar = .JAL (imm, .Regidx 1))
    (aligned : Sail.BitVec.access (sitePC base i + imm.signExtend 64) 0 = 0#1) :
    let target := sitePC base i + imm.signExtend 64
    let t := entered s target (fallPC base i)
    BodyReplay base (link initial) s [event base i] t ∧ Frame p initial t ∧
      t.regs.get? .PC = some target ∧ t.regs.get? .x1 = some (fallPC base i) := by
  let ready := prepared base i s
  let target := sitePC base i + imm.signExtend 64
  let updated := put (put s .nextPC target) .x1 (fallPC base i)
  have nextFrame : Frame p initial ready := frame.put .nextPC _ (by decide)
  have atPC : ready.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans pc
  have native := jump_link imm (sitePC base i) (fallPC base i) atPC (read_put _ _ _) aligned
    (entry.platform.profile ready nextFrame.stable.1).1
  have effect : (executeScalar (siteAt i).scalar).run ready = .ok (.Retire_Success ()) updated := by
    rw [op]
    simpa only [ready, prepared, updated, put_replace] using native
  have next : updated.regs.get? .nextPC = some target :=
    (read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _)
  have step := step_with_entry entry frame (site_mem i) pc effect next
  have obs : observed s (sitePC base i) (siteAt i) = event base i := by
    have noData : effectiveAddress s (siteAt i) = 0 := by simp [effectiveAddress, op]
    simp only [observed, noData, event]
  unfold sitePC at obs
  rw [obs] at step
  exact ⟨step, (((frame.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl),
    read_put _ _ _, (read_put_other _ .PC .x1 _ (by decide)).trans (read_put _ _ _)⟩

theorem action_jump {p : Placement} {initial s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual initial base) (cursor : Cursor p initial base 23 s) :
    let t := entered s (actionPC base) (actionResume base)
    BodyReplay base (link initial) s [event base 23] t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (actionPC base) ∧ t.regs.get? .x1 = some (actionResume base) := by
  have displacement : sitePC base 23 + (-182#21).signExtend 64 = actionPC base := action_target base
  have resume : fallPC base 23 = actionResume base := by
    change base + 54#64 + 4#64 = base + 58#64
    rw [BitVec.add_assoc]
    rfl
  have lower := entry.codeBelow
  have aligned := entry.alignment
  have actionNat : (actionPC base).toNat = base.toNat - 128 :=
    BitVec.toNat_sub_of_le (show 128 ≤ base.toNat by omega)
  have jump := jump_at entry cursor.frame cursor.pc (-182#21) rfl
    (halfword_aligned_of_toNat _ (by rw [displacement, actionNat]; omega))
  rwa [displacement, resume] at jump

theorem endpoint_jump {p : Placement} {initial s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual initial base) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (sitePC base 29)) :
    let t := entered s (copyPC base) (endpointResume base)
    BodyReplay base (link initial) s [event base 29] t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (copyPC base) ∧ t.regs.get? .x1 = some (endpointResume base) := by
  have displacement : sitePC base 29 + (-5768#21).signExtend 64 = copyPC base := endpoint_target base
  have resume : fallPC base 29 = endpointResume base := by
    change base + 72#64 + 4#64 = base + 76#64
    rw [BitVec.add_assoc]
    rfl
  have lower := entry.codeBelow
  have aligned := entry.alignment
  have copyNat : (copyPC base).toNat = base.toNat - 5696 := BitVec.toNat_sub_of_le lower
  have jump := jump_at entry frame pc (-5768#21) rfl
    (halfword_aligned_of_toNat _ (by rw [displacement, copyNat]; omega))
  rwa [displacement, resume] at jump

theorem copy_jump {p : Placement} {initial s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual initial base) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (sitePC base 34)) :
    let t := entered s (copyPC base) (copyResume base)
    BodyReplay base (link initial) s [event base 34] t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (copyPC base) ∧ t.regs.get? .x1 = some (copyResume base) := by
  have displacement : sitePC base 34 + (-5786#21).signExtend 64 = copyPC base := copy_target base
  have resume : fallPC base 34 = copyResume base := by
    change base + 90#64 + 4#64 = base + 94#64
    rw [BitVec.add_assoc]
    rfl
  have lower := entry.codeBelow
  have aligned := entry.alignment
  have copyNat : (copyPC base).toNat = base.toNat - 5696 := BitVec.toNat_sub_of_le lower
  have jump := jump_at entry frame pc (-5786#21) rfl
    (halfword_aligned_of_toNat _ (by rw [displacement, copyNat]; omega))
  rwa [displacement, resume] at jump

end Discv5.SendPacket.RISCV64
