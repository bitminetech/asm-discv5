import Proofs.Discv5ShellReceiveMacOSX86PollFrame

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSWait (WaitPlan)
open Discv5.ShellClose.X86_64.MacOS (ripJump)

open Discv5.ShellReceive (ReceiveRequest Event packetCapacity senderCapacity)
open Discv5.ShellReceive.X86_64.Linux (EventImage idle_header_image)
open Discv5.ShellEndpoint.X86_64 (Entry)
open Discv5.Zero.X86_64 (Grants)

inductive PollTail (s u : Cpu) (exports : String → Val) (process : ProcessView)
    (volatile lookup : NativeVolatile) {req : ReceiveRequest} (reply : NativeReceive req) :
    List Access → Cpu → Prop where
  | idle {trace out} (body : Segment s.rip (continuation s) u trace out) :
      PollTail s u exports process volatile lookup reply trace out
  | error {tail out}
      (enter : ServiceRun s u exports errnoImport (atErrno exports u))
      (body : Segment s.rip (continuation s) (completedErrno exports process u lookup) tail out) :
      PollTail s u exports process volatile lookup reply
        (observe u (importedCall errnoImport) :: stubTrace (beforeErrnoStub u) errnoImport ++ tail) out
  | datagram {trace out}
      (body : DatagramReplay s u exports process volatile lookup reply trace out) :
      PollTail s u exports process volatile lookup reply trace out

structure RequestLayout (s : Cpu) (req : ReceiveRequest) : Prop where
  socket : UInt32.ofBitVec ((s.mem.readSize .q s.regs.rdi).truncate 32) = req.socket.descriptor.toUInt32
  size : req.capacity = packetCapacity
  addressSize : req.addressCapacity = senderCapacity

structure SenderGrants (u : Cpu) (exports : String → Val) (process : ProcessView)
    (volatile : NativeVolatile) {req : ReceiveRequest} (reply : NativeReceive req)
    (g : Grants) : Prop where
  native : SenderReceipt (atReceive exports (datagramCall u)) reply
  child : ∀ packet, reply.reply = .transferred packet → Entry .macos g
    (senderChild (completedReceive exports process (datagramCall u) volatile reply))

theorem poll_tail {s t : Cpu} {exports : String → Val} {process : ProcessView}
    {mode : WaitPlan} {poll : SocketPoll mode} {req : ReceiveRequest}
    {api : Cpu} {sp : Val} {returned : Return} {event : Event}
    (volatile lookup : NativeVolatile) (reply : NativeReceive req)
    (space : ReceiveSpace s process) (layout : RequestLayout s req)
    (state : Context s exports t) (clear : t.regs.r13 = 0)
    (pc : t.rip = pollTarget s.rip poll) (memory : t.mem = returned.memory)
    (response : PollResponse poll process sp api returned)
    (finish : poll.finish req reply.reply = .returned event)
    (g : Grants) (sender : ∀ flags nonzero, poll = .ready flags nonzero →
      SenderGrants t exports process volatile reply g) :
    ∃ trace out, PollTail s t exports process volatile lookup reply trace out ∧
      trace.length ≤ 73 ∧ Restored s out ∧ EventImage s out event := by
  obtain ⟨loans, grants⟩ := state.receive_loans space
  cases poll with
  | pending | canceled => cases finish
  | timeout now =>
    cases finish
    obtain ⟨trace, k, run, restored, mem⟩ :=
      idle_return (s := s) (u := t) pc state.stack state.live state.stable.image space.outside
        loans.code loans.stack state.stable.saved space.valid
    rw [state.event, clear] at mem
    exact ⟨_, _, .idle run, by omega, restored, idle_header_image s _ _ 0 mem⟩
  | error errno valid =>
    cases finish
    have read : t.mem.readSize .d process.errnoAddress = errno.toBitVec.zeroExtend 64 := by
      rw [memory]; exact response.2.2
    obtain ⟨tail, call, stub, name, k, run, restored, bytes⟩ :=
      error_to_return (s := s) (u := t) pc state.live state.stack state.stable.image space.outside
        loans.code loans.stack state.stable.saved space.valid state.stable.imports space.errnoTarget
        loans.imports process lookup loans.link errno read
    have code : errno.toBitVec.zeroExtend 64 = (UInt64.ofNat errno.toNat).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
    rw [state.event, code] at bytes
    refine ⟨_, _, .error ⟨call,stub,name⟩ run, ?_, restored, idle_header_image s _ _ _ bytes⟩
    simp [stubTrace, k]
  | ready flags nonzero =>
    cases finish
    have fd : receiveFD t = req.socket.descriptor.toUInt32 := by
      rw [receiveFD, state.descriptor]; exact layout.socket
    have e : DatagramEntry s t process exports req :=
      ⟨loans, pc, state.live, state.event, fd, layout.size, layout.addressSize⟩
    have rights := sender flags nonzero rfl
    obtain ⟨trace, out, run, k, restored, bytes⟩ :=
      datagram_replay e grants volatile lookup reply rights.native g rights.child
    exact ⟨trace, out, .datagram run, k, restored, bytes⟩

end Discv5.ShellReceive.MacOS.X86_64
