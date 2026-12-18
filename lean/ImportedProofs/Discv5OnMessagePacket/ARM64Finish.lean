import ImportedProofs.Discv5OnMessagePacket.ARM64Host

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

variable {j : Nat} {issue : Bool}

/-- The authenticated branch returns exactly the handler's memory. Both
    challenge branches expose the selected record and queue transition. -/
def Result (c : Driver l code d b initial) (i : Input) (t : State) : Prop :=
  OnPing.ARM64.Returned initial t ∧
  match reference i with
  | .authenticated k clear =>
    clear = plaintext i k ∧ ∃ start final events,
      Arrival l i d k initial.mem start.mem ∧
      HandleMessage.ARM64.Boundary (c.handler k start) clear 24 ∧
      HandleMessage.ARM64.Execution (c.handler k start) clear 24 events final ∧
      HandleMessage.ARM64.Result (c.handler k start) (HandleMessage.messageBody clear)
        (HandleMessage.reference clear.data.toList) final ∧
      HandleMessage.ARM64.Settlement (c.handler k start) clear 24 events final ∧
      t.mem = final.mem
  | .reuse k => Publication l i k false (i.pending k) initial.mem t.mem
  | .create k => Publication l i k true (fresh i) initial.mem t.mem

theorem exit_segment (env : Boundary c i)
    (x : Progress c i [.native (route l initial).leave] s)
    (pc : Cursor initial 48 s) (sp : s.sp = resumeSP l) :
    ∃ t, Segment c i [.native (route l initial).leave] s t ∧
      t.mem = s.mem ∧ OnPing.ARM64.Returned initial t := by
  have host := env.host.platform
  obtain ⟨t,path,memory,_,abi⟩ :=
    finish_packet env.valid env.arch host.origin host.entry pc sp x.saves x.fixed
      (host.exit s x.visit pc.pc)
  exact ⟨t,native_segment path,memory,abi⟩

theorem complete_send (env : Boundary c i)
    (head : Positioned c i [.send j issue,.native (route l initial).leave]
      (challengeSlot l j).base .send s)
    (pending : PendingReply l i j issue (outgoing i j issue) initial.mem s.mem)
    (branch : reference i = if issue then .create j else .reuse j) :
    Done c i ((route l initial).send j issue) s (Result c i) := by
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have current := pending.advance env.valid stable
  have hj := current.state.bound
  have bounds := (queue_data env.valid env.capacity env.used env.ingress.outbound.queue).2
  have host := env.host.send m j entered.visit hj call
  obtain ⟨entry,t,ys,path,limit,_,_,_,safe,_,result,back,keep,fx⟩ :=
    SendWhoareyou.ARM64.packet_sent env.valid env.arch hj call
      current.queue bounds current.state.record host
  have seg := send_segment (c := c) (i := i) (j := j) (issue := issue)
    entry path limit safe
  have ready := Progress.advance entered seg keep.2 fx
  obtain ⟨v,leave,last,abi⟩ := exit_segment env ready
    ⟨back.pc,back.live,env.host.platform.image _ ready.visit⟩ back.sp
  apply (launch.append (seg.append leave)).complete
  have posted := current.publish env.valid bounds keep result
  refine ⟨abi,?_⟩
  rw [branch]
  rw [last]
  cases issue <;> exact posted

end Discv5.OnMessagePacket.ARM64
