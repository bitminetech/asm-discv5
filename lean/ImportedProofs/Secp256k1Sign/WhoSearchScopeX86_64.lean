import ImportedProofs.Secp256k1Sign.WhoScopeX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view Protected protect)
open Discv5.RecordBuild.X86_64 (parent_append Covered covered_add covered_self reported EventsSafe)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction)
open Discv5.RecordChange.X86_64 (pushTrace)
open Discv5.RecordBuild.X86_64 (popTrace)

attribute [local irreducible] find slots publicKey

theorem restore_contained : contained s i (badExit s) := by
  simp only [badExit,popTrace,returnSlots,contained,inRange]
  generalize he : s.regs.rsp - 56 = p
  have ret : p + 56#64 = s.regs.rsp := by bv_omega
  simp (config := {decide := true}) [ret,covered_add,covered_self,popInstruction,BitVec.add_assoc]

theorem entry_contained (l : LinkLayout) (live : s.ms = none) :
    contained s i (parentTrace (block l (.args .findRequest)) s) := by
  have shape : (callerEnter 8 4).all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  have sp : s.regs.rsp - 8#64 = s.regs.rsp - 56 + 48#64 := by bv_omega
  have frame := entered_caller_state s 8 4
  rw [open_decoded,prepare,parent_append,parent_events shape,stack_view _ live,
    caller_enter_execution _ _ _ live,argument_events _ (frame.1.trans live),frame.2.1]
  simp only [pushTrace,saveSlots,sp,contained,inRange]
  generalize s.regs.rsp - 56 = p
  simp (config := {decide := true}) [covered_add,covered_self,move,pushInstruction,
    BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem Arrived.inside (x : Arrived a l s i t xs) (left : Opening a l s i) :
    bounded s i (prefixEvents l i s t) := by
  have one := open_frame s left.start.live
  have sp : (execute prepare s).regs.rsp = s.regs.rsp - 56 := one.stack
  have lt : t.ms = none := x.run.abi.2.2.2.2.2.2.2.2.1.trans x.run.loan.entry.running
  have ip : t.rip = s.rip + 29 := x.run.abi.1.trans x.run.loan.back
  obtain ⟨p,f,r,_⟩ := x.run.test l s.rip left.exitOK
  rw [prefixEvents,bounded_append,call_events,one.pc,sp,found_events _ _ lt,ip,
    pending_events _ _ f,p,r,x.run.result]
  constructor
  · have first := entry_contained (i := i) l left.start.live
    simp only [bounded,List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq]
    refine ⟨first,?_⟩
    simp (config := {decide := true}) [contained,inRange,covered_add,covered_self,
      callInstruction,checkStatus,BitVec.add_assoc]
  · cases h : find i with
    | none => simp [bounded]
    | some k =>
      rw [if_neg (pointer_active h left.valid.state.1),pointer_slot h,← match_eq h]
      simp (config := {decide := true}) [-Prod.forall,bounded,contained,inRange,covered_add,
        compareMarker,move,BitVec.add_assoc]

theorem Ignored.inside (x : Ignored a l s i t xs) (h : Opening a l s i) :
    bounded s i (idleEvents l i s t) := by
  rw [idleEvents,bounded_append,exit_decoded,leave_view _ x.before.gate.live,x.position,x.before.gate.sp]
  refine ⟨x.before.inside h,?_⟩
  simp only [bounded,List.mem_singleton,forall_eq]
  exact restore_contained

theorem Gate.inside (l : LinkLayout) (g : Gate s i t) (one : waiting i = some j) :
    bounded s i (invokeEvents l .drawKey t) := by
  have x := draw_key t g.live
  have stack : (execute (drawArgs .key) t).regs.rsp = t.regs.rsp := x.2.2.2.2.1
  rw [invokeEvents,draw_events _ _ g.live,show block l (.args .drawKey) = drawArgs .key from rfl,
    call_events,x.1,stack,g.pc,one,g.sp,g.work]
  simp (config := {decide := true}) [-Prod.forall,bounded,contained,inRange,covered_add,covered_self,
    move,callInstruction,BitVec.add_assoc]

theorem Checked.inside {q auth sha d g env tick tr ts}
    (x : Checked q scope auth l s i j sha d g env tick t u v xs ts tr)
    (h : AnswerEntry q scope auth l s i j sha d g) :
    bounded s i (keyEvents l i s t u v) := by
  rw [keyEvents,bounded_append,bounded_append,x.start.events x.sampled]
  refine ⟨⟨x.arrived.inside h.opening,x.arrived.gate.inside l h.wait⟩,?_⟩
  rw [pointView]
  simp (config := {decide := true}) [-Prod.forall,bounded,contained,inRange,covered_add,covered_self,
    checkStatus,callInstruction,BitVec.add_assoc]

end Discv5.OnWhoareyou.X86_64
