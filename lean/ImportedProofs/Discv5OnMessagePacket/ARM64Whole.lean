import ImportedProofs.Discv5OnMessagePacket.ARM64Unlock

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
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

/-- Run the linked wrapper from its first instruction. The session search
    determines whether an authenticated open is attempted. -/
theorem packet_complete (env : Boundary c i) :
    Done c i ((route l initial).parts i) initial (Result c i) := by
  let rest := match session i with
    | none => (route l initial).finish (reference i)
    | some k => (route l initial).decrypt k ++ (route l initial).finish (reference i)
  have loader := env.host.platform
  obtain ⟨path,pc,sp,arg,frame⟩ := begin_packet env.valid env.arch loader.origin
    loader.entry loader.work
  have first := native_segment (c := c) (i := i) path
  have start : Reached c i ((route l initial).parts i) initial := ⟨[],[],rfl,.nil _⟩
  have head : Positioned c i (.session :: .native (route l initial).key :: rest) 0 .session
      (pushed initial 6) :=
    ⟨⟨Reached.advance start first,⟨(saves_inside env.valid).1,fun _ _ => rfl⟩,
       start_fixed⟩,pc,sp,arg⟩
  obtain ⟨m,launch,entered,call,same⟩ := head.invoke env.valid env.arch loader
  obtain ⟨text,sep,host⟩ := env.host.session m entered.visit call
  have intact := frame.trans same
  obtain ⟨entry,t,ys,run,limit,value,back,safe,held,save,fx⟩ :=
    call.session_run env.valid sep env.arch env.reply env.peer
      ((intact.stable env.valid).before env.valid env.ingress.outbound) host
  have check := session_segment (c := c) (i := i) entry run limit safe
  have ready := Progress.advance entered check save fx
  obtain ⟨jump,next,stay,result⟩ := after_session
    loader.entry ⟨back.pc,back.live,loader.image _ ready.visit⟩
    back.ctx value
  obtain ⟨progress,memory⟩ := ready.localStep jump stay.memory (session_fixed _)
  apply Block.prepend (more := rest)
    (first.append (launch.append (check.append (native_segment jump))))
  unfold rest at progress ⊢
  have branch : located l i = 0#64 ↔ session i = none := env.peer.branch env.valid
  cases hit : session i with
  | none =>
    rw [hit] at progress
    rw [if_pos (branch.mpr hit)] at next
    exact complete_probe env (.inl hit) progress next (stay.stack.trans back.sp)
      stay.context (by rw [memory]; exact (intact.trans held).stable env.valid)
  | some k =>
    rw [hit] at progress
    have ne : located l i ≠ 0#64 := fun h => by
      have miss := branch.mp h
      rw [hit] at miss
      contradiction
    rw [if_neg ne] at next
    exact complete_decrypt env hit ⟨progress,next,stay.stack.trans back.sp,stay.context,result⟩
      (by rw [memory]; exact intact.trans held)

end Discv5.OnMessagePacket.ARM64
