import Proofs.Discv5IDVerifyRISCV64SHARegisters

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Hash.RISCV64

private theorem list_registers {r : Reg} {ops : List Instruction} {s : CPU}
    (preserves : ops.all (fun i => preservesRegister r i.op) = true) :
    (run ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih =>
    rw [List.all_cons, Bool.and_eq_true_iff] at preserves
    change (run rest (i.step s)).reg r = s.reg r
    exact (ih preserves.2).trans (instruction_preserves preserves.1)

private theorem entered_abi_registers (linked : Discv5.Hash.RISCV64.LinkedImage) (kind : Target) (s : CPU) :
    (enteredState linked kind s).reg 3 = s.reg 3 ∧ (enteredState linked kind s).reg 4 = s.reg 4 := by
  constructor <;> simp (config := {decide := true}) [enteredState, CPU.put, CPU.reg]

set_option maxHeartbeats 1000000 in
private theorem copy_entry_registers (linked : Discv5.Hash.RISCV64.LinkedImage) (s : CPU) :
    (copyEntered linked s).reg 3 = s.reg 3 ∧ (copyEntered linked s).reg 4 = s.reg 4 := by
  have gp : (Discv5.Hash.RISCV64.prefixOps linked).all (fun i => preservesRegister 3 i.op) = true := by
    cases linked <;> decide +kernel
  have tp : (Discv5.Hash.RISCV64.prefixOps linked).all (fun i => preservesRegister 4 i.op) = true := by
    cases linked <;> decide +kernel
  obtain ⟨first, second⟩ := entered_abi_registers linked .copy (prefixState linked s)
  exact ⟨first.trans (list_registers gp), second.trans (list_registers tp)⟩

private theorem digest_entry_registers (linked : Discv5.Hash.RISCV64.LinkedImage) (kind : Target) (s : CPU) :
    (digestEntered linked kind s).reg 3 = s.reg 3 ∧ (digestEntered linked kind s).reg 4 = s.reg 4 := by
  have selector (r : Reg) : (afterSelector (digestArgs s)).reg r = (digestArgs s).reg r :=
    instruction_preserves (i := ⟨selectorOp, 4⟩) rfl
  have gp : digestArgOps.all (fun i => preservesRegister 3 i.op) = true := by decide +kernel
  have tp : digestArgOps.all (fun i => preservesRegister 4 i.op) = true := by decide +kernel
  obtain ⟨first, second⟩ := entered_abi_registers linked kind (afterSelector (digestArgs s))
  exact ⟨first.trans ((selector 3).trans (list_registers gp)), second.trans ((selector 4).trans (list_registers tp))⟩

private theorem hash_restore_registers (linked : Discv5.Hash.RISCV64.LinkedImage) (kind : Target) (s : CPU) :
    (restored linked (restoreEntrance kind s)).reg 3 = s.reg 3 ∧
      (restored linked (restoreEntrance kind s)).reg 4 = s.reg 4 := by
  have gp : (restoreOps linked).all (fun i => preservesRegister 3 i.op) = true := by
    cases linked <;> decide +kernel
  have tp : (restoreOps linked).all (fun i => preservesRegister 4 i.op) = true := by
    cases linked <;> decide +kernel
  exact ⟨(list_registers gp).trans (restore_entrance_registers kind s 3),
    (list_registers tp).trans (restore_entrance_registers kind s 4)⟩

private theorem hash_internal_copy_registers {linked : Discv5.Hash.RISCV64.LinkedImage}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {s copied : CPU} {initial m final : RegisterMachine} {events : List Discv5.Copy.RISCV64.Access}
    (view : VirtualState layout m (copyEntered linked s))
    (platform : PlatformCopy layout ordinary p linked s initial)
    (stable : SystemRegistersAgree initial m) (metadata : RAMFrame ordinary initial m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = 7 * (s.reg 11).toNat + 2)
    (trace : ScheduledCopyPath layout ordinary (Discv5.Hash.RISCV64.destination linked .copy) m peers events final)
    (projected : VirtualState layout final copied) : copied.reg 3 = s.reg 3 ∧ copied.reg 4 = s.reg 4 := by
  obtain ⟨entry, _, _, permits⟩ := platform.atCall m view stable metadata
  obtain ⟨serial, _, _, scheduled, _, _, _, kept, _⟩ :=
    actual_hash_copy entry (copy_args_of_view view) peers permits ticks
  rw [← copy_deterministic scheduled trace] at projected
  have preserved (r : Reg) (native : Register) (type : RegisterType native = Addr)
      (safe : Discv5.Copy.RISCV64.WritableRegister native = false)
      (lookup : ∀ q : RegisterMachine, readGpr q r = (q.regs.get? native).map (cast type)) :
      copied.reg r = (copyEntered linked s).reg r := by
    have before := view.regs.gprs r
    have after := projected.regs.gprs r
    rw [lookup] at before after
    rw [applyHistory_regs, kept.protectedRegisters native safe] at after
    exact Option.some.inj (after.symm.trans before)
  obtain ⟨gp, tp⟩ := copy_entry_registers linked s
  exact ⟨(preserved 3 .x3 rfl rfl (fun _ => rfl)).trans gp,
    (preserved 4 .x4 rfl rfl (fun _ => rfl)).trans tp⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem hash_setup_registers {linked : Discv5.Hash.RISCV64.LinkedImage}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {initial child : CPU} {m after : RegisterMachine}
    (geometry : Discv5.Hash.RISCV64.PrefixGeometry initial)
    (code : WrapperLoaded linked (wrappedAddress linked) initial.mem)
    (executable : initial.mem.canExec (wrappedAddress linked) 104 = true)
    (pc : initial.pc = wrappedAddress linked)
    (platform : PeerPlatform layout ordinary m initial)
    (view : VirtualState layout m initial)
    (copyPlatform : PlatformCopy layout ordinary p linked initial m)
    (schedule : SetupSchedule layout ordinary linked initial)
    (actual : SetupTrace layout ordinary linked initial schedule m after)
    (projected : VirtualState layout after child) :
    child.reg 3 = initial.reg 3 ∧ child.reg 4 = initial.reg 4 := by
  obtain ⟨prologue, copyInput, setup, copyLink, copyLinkEffects, nativeEntry, sys, frame, prefixCode⟩ :=
    prefix_peer_run geometry code executable pc platform view schedule.prologue schedule.prefixLength schedule.enterCopy
  obtain ⟨entry, projection, owned, permits⟩ := copyPlatform.atCall copyInput nativeEntry sys frame
  obtain ⟨copyReturn, copied, events, copyTrace, accepted, copiedView, _, resume, _, _, selector, codeAfter,
    perms, _, _, _, afterSys, afterFrame, _⟩ :=
    copy_stage entry nativeEntry projection prefixCode owned permits schedule.copy schedule.copyLength
  obtain ⟨args, selected, final, argsTrace, selectTrace, digestLink, digestLinkEffects, digestView, _, _, _⟩ :=
    digest_peer_run platform copiedView (sys.trans afterSys) (frame.trans afterFrame) perms codeAfter executable
      resume selector schedule.args schedule.argsLength schedule.selector schedule.enterDigest
  have replay : SetupTrace layout ordinary linked initial schedule m final :=
    .complete setup copyLink copyLinkEffects copyTrace accepted argsTrace selectTrace digestLink digestLinkEffects
  rw [replay.deterministic actual] at digestView
  obtain ⟨copyGP, copyTP⟩ :=
    hash_internal_copy_registers nativeEntry copyPlatform sys frame schedule.copy schedule.copyLength copyTrace copiedView
  obtain ⟨digestGP, digestTP⟩ := digest_entry_registers linked (digestKind (initial.reg 13)) copied
  exact ⟨(Option.some.inj ((projected.regs.gprs 3).symm.trans (digestView.regs.gprs 3))).trans
    (digestGP.trans copyGP), (Option.some.inj ((projected.regs.gprs 4).symm.trans (digestView.regs.gprs 4))).trans
    (digestTP.trans copyTP)⟩

theorem hash_sha_registers_on_return {linked : Discv5.Hash.RISCV64.LinkedImage}
    {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {initial child raw : CPU} {m before after : RegisterMachine}
    {schedule : HashSchedule layout ordinary linked initial} {footprint : ChildFootprint} {events : List Access}
    (platform : PeerPlatform layout ordinary m initial)
    (ready : DigestReady linked initial child)
    (stable : SystemRegistersAgree m before) (frame : RAMFrame ordinary m before)
    (admitted : DigestLoans layout ordinary linked initial m)
    (projected : VirtualState layout before child) (resultView : VirtualState layout after raw)
    (trace : DigestTrace layout ordinary linked initial schedule child footprint before raw events after)
    (selected : initial.reg 13 = 0) :
    (restored linked (restoreEntrance (digestKind (initial.reg 13)) raw)).reg 3 = child.reg 3 ∧
      (restored linked (restoreEntrance (digestKind (initial.reg 13)) raw)).reg 4 = child.reg 4 := by
  obtain ⟨restoredGP, restoredTP⟩ := hash_restore_registers linked (digestKind (initial.reg 13)) raw
  cases trace with
  | sha _ entry actual _ =>
    have access := (admitted.sha selected child ready).1
    obtain ⟨gp, tp⟩ := sha_child_registers entry access.fetchTail platform stable ready.permissions frame
      projected schedule.shaLength actual resultView
    exact ⟨restoredGP.trans gp, restoredTP.trans tp⟩
  | keccak _ reject => exact (reject selected).elim


end Discv5.IDVerify.RISCV64
