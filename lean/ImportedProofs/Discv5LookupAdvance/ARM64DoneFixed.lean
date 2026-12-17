import ImportedProofs.Discv5LookupAdvance.ARM64RequestPost
import Proofs.Discv5NodesRecordARM64EmitPlatform

namespace Discv5.EmitDone.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in write64_outside)
open Discv5.Copy.ARM64 (Within)

open Discv5.PacketEncode.ARM64 (fixedRegs)
set_option maxRecDepth 32000
set_option maxHeartbeats 4600000

open Discv5.Action.ARM64 (sitePC)
open Discv5.Bucket.ARM64 (Access)
open Discv5.Bucket.ARM64 (saveOrder savedBytes saved_length slot slot_second saved_pair loadPair load_offset
  load_last sp_aligned)

open Discv5.NodeFind.ARM64 (keptMachine)

theorem lookup_topPair {actual : Nat} {initial s : State} (entry : Entry actual initial) (cursor : AfterCursor initial 24 s) :
    Replay initial.pc (continuation initial) s [⟨sitePC initial.pc 24, some ((stack initial).base, 16), none⟩]
      (returnReady initial s) := by
  have aligned : s.spAligned = true := sp_aligned (by rw [cursor.sp]; exact stack_aligned entry)
  have left : s.mem.canRead s.sp 8 = true := by
    rw [cursor.sp]
    have grant := cursor.saved.grants 0 (by decide)
    change s.mem.canRead ((stack initial).base + 0#64) 8 = true at grant
    simpa only [BitVec.add_zero] using grant
  have right : s.mem.canRead (s.sp + 8) 8 = true := by
    rw [cursor.sp]
    exact cursor.saved.grants 1 (by decide)
  have effect : (program initial.pc).evalInst instructions[24]! s = returnReady initial s := by
    change (program initial.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s = _
    rw [eval_shared, load_last _ _ aligned left right]
    unfold loadPair
    have restoreSP : s.sp + 96#64 = initial.sp := by
      rw [cursor.sp]
      exact BitVec.sub_add_cancel _ _
    have pair := saved_pair initial 6 (by decide) (k := 0) (by decide)
    have a : (spilled initial).read64 (stack initial).base = initial.readReg64 (.gpr 29) := by
      have x := pair.1
      change (spilled initial).read64 ((stack initial).base + 0#64) = _ at x
      simpa only [BitVec.add_zero] using x
    have b : (spilled initial).read64 ((stack initial).base + 8#64) = continuation initial := pair.2
    change (((s.writeReg64 .sp (s.sp + 96#64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
      (s.mem.read64 (s.sp + 8#64))).advancePC = _
    have sa := cursor.saved.words 0 (by decide)
    have sb := cursor.saved.words 1 (by decide)
    change s.mem.read64 ((stack initial).base + 0#64) =
      (spilled initial).read64 ((stack initial).base + 0#64) at sa
    rw [BitVec.add_zero] at sa
    change s.mem.read64 ((stack initial).base + 8#64) =
      (spilled initial).read64 ((stack initial).base + 8#64) at sb
    rw [restoreSP, cursor.sp, sa, sb, a, b]
    change _ = _
    have pc := Discv5.Action.ARM64.site_advance initial.pc 24
    unfold returnReady
    exact congrArg (fun x : Address => (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29)
      (initial.readReg64 (.gpr 29))).writeReg64 .lr (continuation initial)).setPC x) (cursor.pc.symm ▸ pc)
  have obs : observe s instructions[24]! = ⟨sitePC initial.pc 24, some ((stack initial).base, 16), none⟩ := by
    change (⟨s.pc, some (s.sp, 16), none⟩ : Access) = _
    rw [cursor.pc, cursor.sp]
    rfl
  exact cursor.instruction entry effect obs

theorem lookup_finish {actual : Nat} {initial first : State} (entry : Entry actual initial)
    (cursor : AfterCursor initial 19 first) :
    ∃ t, Replay initial.pc (continuation initial) first (finishTrace initial) t ∧
      t.pc = continuation initial ∧ keptMachine t = keptMachine first ∧
      t.readReg64 (.gpr 18) = first.readReg64 (.gpr 18) ∧ t.mem = first.mem := by
  obtain ⟨prefixRun, restored⟩ := popBody entry cursor 5 (by decide)
  let mid := restoreBody initial first 5
  let prepared := returnReady initial mid
  let t := prepared.setPC (continuation initial)
  have c24 : AfterCursor initial 24 mid := restored
  have top := lookup_topPair entry c24
  have lr : prepared.readReg64 .lr = continuation initial := rfl
  have lastStep : (program initial.pc).evalInst instructions[25]! prepared = t := by
    change prepared.setPC (prepared.readReg64 .lr) = _
    rw [lr]
  have last := retire_body (current := prepared) entry 25 c24.saved.loaded cursor.live rfl lastStep
  exact ⟨t,prefixRun.append (top.append last),rfl,rfl,rfl,rfl⟩

theorem lookup_fixed {actual : Nat} {s final : State} {events : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (zero : Equal Zero.ARM64.requirements)
    (entry : Entry actual s) (done : Completed s final events) : fixedRegs final = fixedRegs s := by
  obtain ⟨v, actionTrace, actionReplay, actionLength, result, resumed, live, sp, source, count, perms⟩ :=
    invoke_action action entry
  obtain ⟨boundary, contract⟩ := action_result entry result perms
  have entered := prepare entry
  have keep := NodesRecord.ARM64.action_platform action zero (action_caller entry) actionReplay
  have fixed := (action.abi actual (actionEntryState s) v actionTrace (action_caller entry) actionReplay).2.2.2
    18 (by decide) (by decide) (by decide) (by decide)
  by_cases fits : Fits s
  · rw [if_pos fits] at contract
    obtain ⟨out, added, header, actionFrame⟩ := contract
    have writable : v.mem.canWrite (v.readReg64 .x0 + 48#64) 8 = true := by
      rw [out]
      exact payload_writable entry boundary fits 48 8 (by decide)
    have nz : v.readReg64 .x0 ≠ 0#64 := out.symm ▸ output_positive entry fits
    have foundReady := copy_boundary entry boundary fits out
    have transferred := payload entry (boundary.callerImage entry) (foundReady.callerImage entry) live resumed writable nz
    obtain ⟨w, copyTrace, copyReplay, copyLength, at19, stack, copied, copyFrame, copyPerms⟩ :=
      invoke_copy copy entry foundReady fits out source live sp
    have inCopy {a : Address} (hit : Within ((actionBytes s).base + 16#64) 32 a) : (actionBytes s).Contains a := by
      obtain ⟨i, fit, rfl⟩ := hit
      rw [BitVec.add_assoc, show 16#64 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      exact offset_in (action_extent_valid entry fits) (by change 16 + i < 56; omega)
    have copyBoundary : Boundary s w.mem := ⟨copyPerms, fun a noStack noLoan =>
      (copyFrame a (fun hit => noLoan (action_inside_loan entry fits a (inCopy hit)))).trans (foundReady.cells a noStack noLoan)⟩
    have copyKept := (copy.effects (copyEntryState s v) w copyTrace
      (call_copy_entry entry foundReady fits out source live sp) copyReplay).1
    have cursor : AfterCursor s 19 w := ⟨at19, copyReplay.2.2, copyBoundary.saved entry, stack⟩
    obtain ⟨t,terminal,ret,machine,x18,_⟩ := lookup_finish entry cursor
    let trace : Transcript := ⟨enterTrace s,actionTrace,payloadTrace s v,copyTrace,finishTrace s⟩
    have emitted : Completed s t trace :=
      .emitted entered rfl rfl actionReplay nz transferred rfl rfl copyReplay terminal ret
    rw [(completed_unique action copy entry done emitted).1]
    have k := congrArg keptMachine copyKept
    have r := congrArg (fun q => q.readReg64 (.gpr 18)) copyKept
    exact PacketEncode.ARM64.platform_of_kept (machine.trans (k.trans keep)) (x18.trans (r.trans fixed))
  · rw [if_neg fits] at contract
    have branch := reject_branch entry (boundary.callerImage entry) live resumed contract.1
    have cursor : AfterCursor s 19 (rejectState s v) := ⟨rfl,live,boundary.saved entry,sp⟩
    obtain ⟨t,terminal,ret,machine,x18,_⟩ := lookup_finish entry cursor
    let trace : Transcript := ⟨enterTrace s,actionTrace,[plain s 13],[],finishTrace s⟩
    have dropped : Completed s t trace :=
      .dropped entered rfl rfl actionReplay contract.1 branch rfl rfl terminal ret
    rw [(completed_unique action copy entry done dropped).1]
    exact PacketEncode.ARM64.platform_of_kept (machine.trans keep) (x18.trans fixed)

end Discv5.EmitDone.ARM64
