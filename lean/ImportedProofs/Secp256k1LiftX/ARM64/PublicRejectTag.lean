import ImportedProofs.Secp256k1LiftX.ARM64.PublicEntry
import ImportedProofs.Secp256k1LiftX.ARM64.PeerTrace

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canRead)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow viewMemory_refines viewMemory_scoped)

theorem after_tag_access {s : State} (h : PrefixEntry s) : ExitAccess (afterTag s) := by
  have result := tag_outcome s h
  have saveBase : (afterTag s).sp + 192#64 = s.sp - 96#64 := by
    rw [result.stack]
    bv_omega
  constructor
  · rw [saveBase]
    exact h.stackWrites.frameAligned
  · intro i
    rw [result.memory, saveBase]
    exact writeWords_canRead _ _ _ _ _ _ (h.stackReads i)

private theorem rejected_tag_trace {s t : State} (same : WrapperPublic s t)
    (hs : PrefixEntry s) (ht : PrefixEntry t)
    (rs : InvalidTagResult s) (rt : InvalidTagResult t) :
    decodedEvents Block.tag.ops s ++ decodedEvents Block.leave.ops (afterTag s) =
      decodedEvents Block.tag.ops t ++ decodedEvents Block.leave.ops (afterTag t) := by
  have left := tag_outcome s hs
  have right := tag_outcome t ht
  have loc : (afterTag s).pc = (afterTag t).pc := by
    rw [left.pc, right.pc, same.pc]
    exact congrArg (fun b : BitVec 8 => t.pc + if b = 2#8 ∨ b = 3#8 then 0x40#64 else 0x1bc#64) same.tag
  have sp : (afterTag s).sp = (afterTag t).sp := by rw [left.stack, right.stack, same.sp]
  have link : (afterTagReject s).pc = (afterTagReject t).pc :=
    rs.returned.pc.trans (same.link.trans rt.returned.pc.symm)
  exact congrArg₂ List.append (same.tag_events hs ht)
    (exit_public loc sp (after_tag_access hs) (after_tag_access ht) link)

theorem LiftEntry.schedule_view {s : State} (entry : LiftEntry s)
    {events : List InstructionObservation} {serial : State}
    (path : LinkedExecution (images s.pc) (wrapperView s) events serial)
    (returned : serial.pc = s.readReg64 .lr)
    (env : BorrowEnvironment (wrapperScope s) (fun _ => True)) (tick : Nat) :
    ∃ out, LinkedSchedule (images s.pc) env tick s events out ∧ out.pc = s.readReg64 .lr := by
  let scope := wrapperScope s
  have loans : ChildBorrow scope scope := ⟨fun _ h => h, fun _ h => h⟩
  have permissions : ScopedPermissions scope (wrapperView s).mem := viewMemory_scoped _ _
  have memory := viewMemory_refines scope s.mem entry.wrapper_materialized
  obtain ⟨out, run, projection, _, _⟩ :=
    Discv5.MessageDecrypt.ARM64.LinkedExecution.schedule_refined path loans env permissions tick s
      (wrapper_view_projection s) memory
  have pc : serial.pc = out.pc := by
    simpa only [projection_pc] using congrArg State.pc projection
  exact ⟨out, run, pc.symm.trans returned⟩

/-- Complete malformed-tag rejection has equal timed observations for two
    public-equivalent callers under independently admissible peers. -/
theorem WrapperPublic.rejected_tag_schedule {s t : State} (same : WrapperPublic s t)
    (hs : LiftEntry s) (ht : LiftEntry t) (rejected : rejectedTag s)
    (envS : BorrowEnvironment (wrapperScope s) (fun _ => True))
    (envT : BorrowEnvironment (wrapperScope t) (fun _ => True)) (tickS tickT : Nat) :
    ∃ events outS outT instructions,
      LinkedSchedule (images s.pc) envS tickS s events outS ∧
      LinkedSchedule (images t.pc) envT tickT t events outT ∧
      outS.pc = s.readReg64 .lr ∧ outT.pc = t.readReg64 .lr ∧ instructions = events.length := by
  have sEntry := hs.wrapper_view.entryGeometry.prefix
  have tEntry := ht.wrapper_view.entryGeometry.prefix
  have sResult := invalid_tag_replay (wrapperView s) sEntry rejected
  have rightRejected : rejectedTag t := by
    change originalTag t ≠ 2#8 ∧ originalTag t ≠ 3#8
    rw [← same.tag]
    exact rejected
  have tResult := invalid_tag_replay (wrapperView t) tEntry rightRejected
  have view : WrapperPublic (wrapperView s) (wrapperView t) :=
    ⟨same.pc, same.sp, same.resultAddress, same.pointAddress, same.link, same.tag, same.coordinate⟩
  have trace := rejected_tag_trace view sEntry tEntry sResult tResult
  obtain ⟨outS, runS, retS⟩ := hs.schedule_view sResult.native sResult.returned.pc envS tickS
  obtain ⟨outT, runT, retT⟩ := ht.schedule_view tResult.native tResult.returned.pc envT tickT
  rw [← trace] at runT
  exact ⟨_, outS, outT, _, runS, runT, retS, retT, rfl⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
