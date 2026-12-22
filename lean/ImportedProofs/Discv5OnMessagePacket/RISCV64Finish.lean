import ImportedProofs.Discv5OnMessagePacket.RISCV64Host

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)
open RequestDispatch (Chain)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)
open PacketEncode.RISCV64 (ramView)
open PacketEncode.RISCV64 (fixedRegs)


variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

variable {j : Nat} {issue : Bool}

/-- The authenticated branch returns exactly the handler's memory. Both
    challenge branches expose the selected record and queue transition. -/
def Result (c : Driver p linked l code d b initial) (i : Input) (t : Machine) : Prop :=
  OnPing.RISCV64.Returned initial t ∧
  match reference i with
  | .authenticated k clear =>
    clear = plaintext i k ∧ ∃ start final events,
      Arrival l i d k (ramView p initial) (ramView p start) ∧
      HandleMessage.RISCV64.Boundary (c.handler k start) clear 24 ∧
      HandleMessage.RISCV64.Execution (c.handler k start) clear 24 events final ∧
      HandleMessage.RISCV64.Result (c.handler k start) (HandleMessage.messageBody clear)
        (HandleMessage.reference clear.data.toList) final ∧
      HandleMessage.RISCV64.Settlement (c.handler k start) clear 24 events final ∧
      t.mem = final.mem
  | .reuse k => Publication l i k false (i.pending k) (ramView p initial) (ramView p t)
  | .create k => Publication l i k true (fresh i) (ramView p initial) (ramView p t)

theorem exit_segment (env : Boundary c i)
    (x : Progress c i [.native (route linked l initial).leave] s)
    (pc : s.regs.get? .PC = some (sitePC (MessageDecrypt.RISCV64.callerAddress linked) 57)) (sp : s.regs.get? .x2 = some (resumeSP l)) :
    ∃ t, Segment c i [.native (route linked l initial).leave] s t ∧
      t.mem = s.mem ∧ OnPing.RISCV64.Returned initial t := by
  have host := env.host.platform
  obtain ⟨t,path,frame,memory,_,abi⟩ :=
    finish_packet env.valid env.arch host.origin host.entry host.distinct pc sp x.saves x.fixed
      (host.exit s x.visit pc)
  exact ⟨t,native_segment path (.same memory (NodeAdd.RISCV64.bucket_kept frame.stable.1)),memory,abi⟩

theorem complete_send (env : Boundary c i)
    (head : Positioned c i [.send j issue,.native (route linked l initial).leave]
      (challengeSlot l j).base .send s)
    (pending : PendingReply l i j issue (outgoing i j issue) (ramView p initial) (ramView p s))
    (branch : reference i = if issue then .create j else .reuse j) :
    Done c i ((route linked l initial).send j issue) s (Result c i) := by
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have current := pending.advance env.valid stable
  have hj := current.state.bound
  have bounds := (queue_data env.valid env.capacity env.used env.ingress.outbound.queue).2
  obtain ⟨proj,unique,host⟩ := env.host.send m j entered.visit hj call
  have queue := current.queue
  have record := current.state.record
  rw [← env.host.sendPlace] at queue record
  obtain ⟨entry,t,ys,path,limit,_,_,safe,_,_,result,back,keep,fx⟩ :=
    SendWhoareyou.RISCV64.packet_sent env.valid env.arch hj call
      queue bounds record env.host.sendTarget proj unique host
  rw [env.host.sendPlace] at result keep
  have seg := send_segment (c := c) (i := i) (j := j) (issue := issue)
    entry path limit safe
  have ready := Progress.advance entered seg keep.2 fx
  obtain ⟨v,leave,last,abi⟩ := exit_segment env ready
    back.pc back.sp
  apply (launch.append (seg.append leave)).complete
  have posted := current.publish env.valid bounds keep result
  refine ⟨abi,?_⟩
  rw [branch]
  have same : ramView p v = ramView p t := by simp only [ramView,view,last]
  rw [same]
  cases issue <;> exact posted

end Discv5.OnMessagePacket.RISCV64
