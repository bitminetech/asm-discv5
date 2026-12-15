import Proofs.Discv5ShellReceiveMacOSArm64PollIdle
import Proofs.Discv5ShellReceiveMacOSArm64DatagramReplay

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (ReceiveRequest Event)
open Discv5.ShellReceive.MacOSWait (WaitPlan)

inductive PollExit (base stop : Address) (exports : String → Address) (s : State)
    (process : ProcessView) (abi lookup : ABICompletion) {req : ReceiveRequest}
    (reply : NativeReceive req) : List Observation → State → Prop where
  | expired {tr t} (run : Segment base stop s tr t) : PollExit base stop exports s
      process abi lookup reply tr t
  | failed {tr t} (run : ReceiveTail base stop exports process lookup s tr t) :
      PollExit base stop exports s process abi lookup reply tr t
  | received {tr t} (run : DatagramReplay base stop s exports process abi lookup reply tr t) :
      PollExit base stop exports s process abi lookup reply tr t

structure ReadyLoans (base stop : Address) (exports : String → Address) (s : State)
    (process : ProcessView) (abi : ABICompletion) {req : ReceiveRequest}
    (reply : NativeReceive req) : Prop where
  entry : DatagramEntry base stop s exports process req
  sender : SenderReceipt process (datagramState s 8) reply
  endpoint : ∀ packet, reply.reply = .transferred packet →
    SenderLoans base (completedReceive base exports process (datagramState s 8) abi reply)

theorem poll_exit {base stop : Address} {s api : State} {exports : String → Address}
    {mode : WaitPlan} {poll : SocketPoll mode} {process : ProcessView}
    {req : ReceiveRequest} (reply : NativeReceive req) {r : ServiceReturn}
    (abi lookup : ABICompletion)
    (response : PollReply poll process api r) (memory : s.mem = r.memory)
    (pc : s.pc = sitePC base (pollDest poll)) (live : s.status = .Running)
    (h : ErrorLoans base stop exports process s.sp (s.readReg64 (.gpr 21)) s.mem)
    (safe : EventApart s) (aligned : s.spAligned = true)
    (slide : (base - Linked.base) &&& 0xfff#64 = 0)
    (ready : pollDest poll = 180 → ReadyLoans base stop exports s process abi reply) :
    ∃ out trace event, PollExit base stop exports s process abi lookup reply trace out ∧
      trace.length ≤ 90 ∧ Reloaded s out ∧ EventImage out.mem (s.readReg64 (.gpr 21)) event ∧
      poll.finish req reply.reply = .returned event := by
  have spec := response.result
  cases poll with
  | pending | canceled => contradiction
  | timeout immediate =>
    obtain ⟨out,trace,n,run,restored,_,result⟩ := timeout_return h.idle safe aligned pc live
    exact ⟨out,trace,_,.expired run,by omega,restored,result,rfl⟩
  | ready flags nz =>
    have loans := ready rfl
    obtain ⟨trace,out,run,n,restored,result⟩ :=
      datagram_replay loans.entry abi lookup reply loans.sender loans.endpoint
    exact ⟨out,trace,_,.received run,n,restored,result,rfl⟩
  | error errno pos =>
    obtain ⟨stub,tail,call,transfer,name,run,n,m,writes,_,_⟩ :=
      error_to_return h.idle h.imports slide pc live aligned lookup process h.readable
    let u := resumedErrno base exports s lookup process
    have stored : (idleWritten (errorOutput u)).mem = idleBytes s.mem (s.readReg64 (.gpr 21))
        ((s.mem.read32 process.errnoAddress).zeroExtend 64) := writes
    have restored := idle_reloaded (s := s) (t := idleWritten (errorOutput u)) live rfl safe stored
    refine ⟨_,_,nativeIdle errno,.failed (.lookupError call transfer name run),?_,restored,?_,rfl⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · have code : errno.toBitVec.zeroExtend 64 = (UInt64.ofNat errno.toNat).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth]
      have error : s.mem.read32 process.errnoAddress = errno.toBitVec := by
        rw [memory]; exact spec.2
      rw [writes,error,code]
      exact idle_image _ _ _

end Discv5.ShellReceive.MacOS.ARM64
