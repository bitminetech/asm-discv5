import Proofs.Discv5SetEndpointRISCV64Control

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement jump_link put_replace)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def enterEntrySet (base : Address) (offset : Nat) (s : Machine) : Machine :=
  put (put (put s .nextPC (entrySetPC base)) .x1 (resumePC base offset)) .PC (entrySetPC base)

theorem enter_entry_set {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) (i : SiteIndex)
    (pc : t.regs.get? .PC = some (sitePC base i)) (imm : BitVec 21)
    (opcode : (siteAt i).scalar = .JAL (imm, .Regidx 1))
    (size : (siteAt i).encoding.width = 4)
    (edge : BitVec.ofNat 64 (siteAt i).offset + imm.signExtend 64 = -544#64)
    (halfword : Sail.BitVec.access (entrySetPC base) 0 = 0#1) :
    let u := enterEntrySet base (siteAt i).offset t
    Replay p base (link s) t [.caller (observation t base i)] u ∧
      Frame p s u ∧ u.regs.get? .PC = some (entrySetPC base) ∧
      u.regs.get? .x1 = some (resumePC base (siteAt i).offset) ∧ u.mem = t.mem := by
  let ready := prepared base i t
  let resume := resumePC base (siteAt i).offset
  let child := entrySetPC base
  have preparedFrame := frame.put .nextPC (fallPC base i) rfl
  have preservedPC : ready.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have continuation : fallPC base i = resume := by
    unfold fallPC sitePC resume
    rw [size, address_offset]
    rfl
  have fall : ready.regs.get? .nextPC = some resume := (read_put _ _ _).trans (congrArg some continuation)
  have address : sitePC base i + imm.signExtend 64 = child := by
    unfold sitePC child entrySetPC
    rw [BitVec.add_assoc, edge, BitVec.sub_eq_add_neg]
  have effect := jump_link imm (sitePC base i) resume preservedPC fall
    (address.symm ▸ halfword) (entry.platform.profile ready preparedFrame.stable.1).1
  rw [address] at effect
  let changed := put (put t .nextPC child) .x1 resume
  have executed : (executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) changed := by
    rw [opcode]
    change (Discv5.Bucket.RISCV64.executeScalar (.JAL (imm, .Regidx 1))).run ready = _
    rw [effect]
    unfold changed ready prepared
    rw [put_replace]
  have next : changed.regs.get? .nextPC = some child :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact ⟨retire_at i entry frame pc executed next,
    ((frame.put .nextPC child rfl).put .x1 resume rfl).put .PC child rfl,
    read_put _ _ _, (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _), rfl⟩


def enterStoreBE (base : Address) (offset : Nat) (s : Machine) : Machine :=
  put (put (put s .nextPC (storeBEPC base)) .x1 (resumePC base offset)) .PC (storeBEPC base)

theorem enter_store_be {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) (i : SiteIndex)
    (pc : t.regs.get? .PC = some (sitePC base i)) (imm : BitVec 21)
    (opcode : (siteAt i).scalar = .JAL (imm, .Regidx 1))
    (size : (siteAt i).encoding.width = 4)
    (edge : BitVec.ofNat 64 (siteAt i).offset + imm.signExtend 64 = -4816#64)
    (halfword : Sail.BitVec.access (storeBEPC base) 0 = 0#1) :
    let u := enterStoreBE base (siteAt i).offset t
    Replay p base (link s) t [.caller (observation t base i)] u ∧
      Frame p s u ∧ u.regs.get? .PC = some (storeBEPC base) ∧
      u.regs.get? .x1 = some (resumePC base (siteAt i).offset) ∧ u.mem = t.mem := by
  let ready := prepared base i t
  let resume := resumePC base (siteAt i).offset
  let child := storeBEPC base
  have preparedFrame := frame.put .nextPC (fallPC base i) rfl
  have preservedPC : ready.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have continuation : fallPC base i = resume := by
    unfold fallPC sitePC resume
    rw [size, address_offset]
    rfl
  have fall : ready.regs.get? .nextPC = some resume := (read_put _ _ _).trans (congrArg some continuation)
  have address : sitePC base i + imm.signExtend 64 = child := by
    unfold sitePC child storeBEPC
    rw [BitVec.add_assoc, edge, BitVec.sub_eq_add_neg]
  have effect := jump_link imm (sitePC base i) resume preservedPC fall
    (address.symm ▸ halfword) (entry.platform.profile ready preparedFrame.stable.1).1
  rw [address] at effect
  let changed := put (put t .nextPC child) .x1 resume
  have executed : (executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) changed := by
    rw [opcode]
    change (Discv5.Bucket.RISCV64.executeScalar (.JAL (imm, .Regidx 1))).run ready = _
    rw [effect]
    unfold changed ready prepared
    rw [put_replace]
  have next : changed.regs.get? .nextPC = some child :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact ⟨retire_at i entry frame pc executed next,
    ((frame.put .nextPC child rfl).put .x1 resume rfl).put .PC child rfl,
    read_put _ _ _, (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _), rfl⟩


end Discv5.SetEndpoint.RISCV64
