import ImportedProofs.Discv5OnMessagePacket.ARM64Issue

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open RequestDispatch (Chain)
open Crypto.ARM64.Imported (InstructionObservation)
open PacketEncode.ARM64 (fixedRegs)


variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

theorem probe_to (env : Boundary c i) {more : List (Part Access)}
    (start : Progress c i ((route l initial).probe ++ more) s)
    (pc : Cursor initial (entrySite .probe) s)
    (ptr : s.sp = resumeSP l) (ctx : Context l.scratch.base s)
    (prior : Reply.Stable l initial.mem s.mem) :
    ∃ t, Segment c i (route l initial).probe s t ∧ Progress c i more t ∧
      Cursor initial (if choice l (probe i) = 0 then entrySite .allocate else entrySite .send) t ∧
      t.sp = resumeSP l ∧ Context l.scratch.base t ∧
      t.readReg64 (.gpr 21) = (choice l (probe i)) ∧ Survey l i s.mem t.mem := by
  have data := env.ingress.advance env.valid prior
  have queue := (queue_data env.valid env.capacity env.used data.outbound.queue).1
  obtain ⟨m,path,ready,back,value,frame,sent⟩ :=
    perform_scan (more := .native (route l initial).slot :: more) env (pass := .probe)
      ⟨start,pc,ptr,ctx⟩ data.scan
  have checked := survey env.valid data queue frame sent
  have host := env.host.platform
  obtain ⟨jump,next,stay,saved⟩ := after_probe
    host.entry ⟨back.pc,back.live,host.image _ ready.visit⟩ back.ctx value
  obtain ⟨progress,memory⟩ :=
    ready.localStep jump stay.memory (slot_fixed _)
  refine ⟨_,path.append (native_segment jump),progress,next,stay.stack.trans back.sp,
    stay.context,saved,?_⟩
  rw [memory]
  exact checked

theorem complete_probe (env : Boundary c i) (failed : NoKey i)
    (start : Progress c i ((route l initial).finish (reference i)) s)
    (pc : Cursor initial (entrySite .probe) s)
    (ptr : s.sp = resumeSP l) (ctx : Context l.scratch.base s)
    (prior : Reply.Stable l initial.mem s.mem) :
    Done c i ((route l initial).finish (reference i)) s (Result c i) := by
  have fallbackEq := fallback (Classical.choice env.decoded) failed
  cases selected : (probe i).selected with
  | none =>
    obtain ⟨j,hit,eq,hj,_⟩ := create_path selected
    have branch := fallbackEq.trans eq
    rw [branch,Route.finish] at start ⊢
    obtain ⟨t,path,ready,next,sp,context,_,checked⟩ := probe_to env start pc ptr ctx prior
    rw [if_pos ((choice_zero env.valid).2 selected)] at next
    exact path.prepend (complete_allocate env hj branch selected hit
      ⟨ready,next,sp,context⟩ prior checked)
  | some j =>
    have branch := fallbackEq.trans (reuse_path selected).1
    rw [branch,Route.finish] at start ⊢
    obtain ⟨t,path,ready,next,sp,context,saved,checked⟩ := probe_to env start pc ptr ctx prior
    have nz : choice l (probe i) ≠ 0 := fun h => by
      have no := (choice_zero env.valid).1 h
      rw [selected] at no
      contradiction
    rw [if_neg nz] at next
    rw [choice,selected] at saved
    have pending := checked.pending env.valid (env.ingress.advance env.valid prior).pending selected
    apply path.prepend
    exact complete_send (issue := false) env ⟨ready,next,sp,context,saved⟩
      ⟨pending.state.initial prior.state,pending.queue,prior.actions.trans pending.unchanged⟩ branch

end Discv5.OnMessagePacket.ARM64
