import ImportedProofs.Discv5OnMessagePacket.X86_64Host

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)
open RequestDispatch (Chain)
open Crypto.X86_64 (byteView)
open PacketEncode.X86_64 (fixedRegs)


variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

variable {j : Nat} {issue : Bool}

/-- The authenticated branch returns exactly the handler's memory. Both
    challenge branches expose the selected record and queue transition. -/
def Result (c : Driver auth l code d b initial) (i : Input) (t : Cpu) : Prop :=
  OnPing.X86_64.Returned initial t ∧
  match reference i with
  | .authenticated k clear =>
    clear = plaintext i k ∧ ∃ start final events,
      Arrival l i d k (byteView initial.mem) (byteView start.mem) ∧
      HandleMessage.X86_64.Boundary (c.handler k start) clear 24 ∧
      HandleMessage.X86_64.Execution (c.handler k start) clear 24 events final ∧
      HandleMessage.X86_64.Result (c.handler k start) (HandleMessage.messageBody clear)
        (HandleMessage.reference clear.data.toList) final ∧
      HandleMessage.X86_64.Settlement (c.handler k start) clear 24 events final ∧
      t.mem = final.mem
  | .reuse k => Publication l i k false (i.pending k) (byteView initial.mem) (byteView t.mem)
  | .create k => Publication l i k true (fresh i) (byteView initial.mem) (byteView t.mem)

theorem exit_segment (env : Boundary c i)
    (x : Progress c i [.native (route l initial).leave] s)
    (pc : Cursor initial 49 s) (sp : s.regs.rsp = resumeSP l) :
    ∃ t, Segment c i [.native (route l initial).leave] s t ∧
      t.mem = s.mem ∧ OnPing.X86_64.Returned initial t := by
  have host := env.host.platform
  obtain ⟨t,path,memory,_,abi⟩ :=
    finish_packet env.valid env.arch host.origin host.entry pc sp x.saves x.fixed
      host.exit
  exact ⟨t,native_segment path,memory,abi⟩

theorem complete_send (env : Boundary c i)
    (head : Positioned c i [.send j issue,.native (route l initial).leave]
      (challengeSlot l j).base .send s)
    (pending : PendingReply l i j issue (outgoing i j issue) (byteView initial.mem) (byteView s.mem))
    (branch : reference i = if issue then .create j else .reuse j) :
    Done c i ((route l initial).send j issue) s (Result c i) := by
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have current := pending.advance env.valid stable
  have hj := current.state.bound
  have bounds := (queue_data env.valid env.capacity env.used env.ingress.outbound.queue).2
  have host := env.host.send m j entered.visit hj call
  obtain ⟨entry,t,ys,path,limit,_,safe,_,result,back,keep,fx⟩ :=
    SendWhoareyou.X86_64.packet_sent env.valid env.arch hj call
      current.queue bounds current.state.record env.host.sendTarget env.host.links host
  have seg := send_segment (c := c) (i := i) (j := j) (issue := issue)
    env.host.links entry path limit safe
  have ready := Progress.advance entered seg keep.2 fx
  obtain ⟨v,leave,last,abi⟩ := exit_segment env ready
    ⟨back.pc,back.live,env.host.platform.image _ ready.visit⟩ back.sp
  apply (launch.append (seg.append leave)).complete
  have posted := current.publish env.valid bounds keep result
  refine ⟨abi,?_⟩
  rw [branch]
  rw [last]
  cases issue <;> exact posted

end Discv5.OnMessagePacket.X86_64
