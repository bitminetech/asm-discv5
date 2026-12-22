import ImportedProofs.Secp256k1Sign.WhoScopeARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (Protected protect linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {s t u v : State} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.ARM64.Access}

open Discv5.Init.ARM64 (frame_enter frame_return savedTrace restoreTrace)
open private stackEvents pairAccesses from ImportedProofs.Secp256k1Sign.InitSpanARM64
open Discv5.RecordChange.ARM64 (leave_events)

attribute [local irreducible] find slots publicKey

theorem restore_contained (link : Address) :
    contained s i (frameReturnEvents (s.pc + 556) (s.sp - 96) 96 link) := by
  simp (config := {decide := true}) [frame_return,restoreTrace,stackEvents,pairAccesses,
    contained,inRange,covered_add,covered_self,BitVec.add_assoc]

theorem Arrived.contained (a : Arrived l s i t xs) (h : Opening l s i) :
    bounded s i (prefixEvents l i s t) := by
  have entry := open_frame s h.start.save
  have ip := a.run.abi.1.trans a.run.loan.back
  rw [prefixEvents,bounded_append]
  constructor
  · rw [prepare_events _ h.start.save,call_events _ _ s.pc _ entry.pc,entry.pc,
      found_events,ip]
    simp (config := {decide := true}) [bounded,ARM64.contained,inRange,covered_add,covered_self,
      frame_enter,savedTrace,stackEvents,pairAccesses,observation,BitVec.add_assoc]
  · cases f : find i with
    | none => simp [bounded]
    | some j =>
      have read := a.run.readable f
      rw [← a.run.result] at read
      have ok : pointer i ≠ 0#64 := pointer_active f h.valid.state.1
      rw [a.run.test l s.pc,if_neg ok]
      have step := pending_events l (t.setPC (s.pc + 44)) read
      have slot : (t.setPC (s.pc + 44)).readReg64 .x0 = matchAddress i :=
        a.run.result.trans ((pointer_slot f).trans (match_eq f).symm)
      rw [step,slot,show (t.setPC (s.pc + 44)).pc = s.pc + 44 from rfl]
      simp (config := {decide := true}) [bounded,ARM64.contained,inRange,covered_add,
        observation,BitVec.add_assoc]

theorem Ignored.contained (a : Ignored l s i t xs) (h : Opening l s i) (ret : ReturnAccess s) :
    bounded s i (idleEvents l i s t) := by
  obtain ⟨align,read⟩ := a.before.access h ret.restore
  rw [idleEvents,bounded_append,exit_decoded,leave_events _ align read,a.position,a.before.gate.sp]
  exact ⟨a.before.contained h,by simpa only [bounded,List.mem_singleton,forall_eq] using
    (restore_contained (s := s) (i := i) ((dispatch l i t).mem.read64 (s.sp - 96 + 8)))⟩

theorem Gate.contained (l : LinkLayout) (a : Gate s i t) (one : waiting i = some j)
    (read : t.mem.canRead (i.layout.scratch.base + 8) 8 = true) :
    bounded s i (invokeEvents l .drawKey t) := by
  rw [← a.work] at read
  have x := draw_key t read
  have ip : (runDecoded (drawArgs .key) t).pc = s.pc + 84 := by rw [x.1,a.pc,one,BitVec.add_assoc];rfl
  rw [invokeEvents,draw_events _ _ read,show block l (.args .drawKey) = drawArgs .key from rfl,
    call_events _ _ s.pc _ ip,ip,a.pc,one,a.work]
  simp (config := {decide := true}) [bounded,ARM64.contained,inRange,covered_add,
    linear,observation,BitVec.add_assoc]

theorem Checked.contained {sha copy calls tr ts}
    (a : Checked l s i j sha copy calls t u v xs ts tr)
    (h : AnswerEntry l s i j sha copy calls) :
    bounded s i (keyEvents l i s t u v) := by
  rw [keyEvents,bounded_append,bounded_append,a.start.events a.sampled]
  refine ⟨⟨a.arrived.contained h.opening,a.arrived.gate.contained l h.wait
    (h.access _ _ a.arrived).1⟩,?_⟩
  rw [pointView]
  simp (config := {decide := true}) [bounded,ARM64.contained,inRange,covered_add,
    linear,observation,BitVec.add_assoc]

end Discv5.OnWhoareyou.ARM64
