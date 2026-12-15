import Proofs.Discv5ShellReceiveMacOSArm64SenderStore

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity eventCapacity senderCapacity)
open Now (childState savedBase stackBase afterSaves)

open Discv5.ShellReceive.MacOSWait (WaitPlan)
open Now (ReturnedFrame)

structure PollOutput where
  value : Address
  flags : BitVec 16
  errno : BitVec 32

def PollOutput.Matches {mode : WaitPlan} (result : PollOutput) : SocketPoll mode → Prop
  | .error errno _ => pollWord result.value = 0xffffffff ∧ result.errno = errno.toBitVec
  | .ready flags _ => pollWord result.value = 1 ∧ result.flags = flags.toBitVec
  | .timeout _ => pollWord result.value = 0 ∧ result.flags = 0
  | .pending | .canceled => False

def PollOutput.apply (result : PollOutput) (p : ProcessView) (call : State) : ServiceReturn :=
  ⟨result.value,(call.mem.write16 (call.sp + 206) result.flags).write32 p.errnoAddress result.errno⟩

theorem copied_flags (m : Memory) (p a : Address) (flags : BitVec 16) (errno : BitVec 32)
    (apart : ∀ i < 2, Apart (p + BitVec.ofNat 64 i) a 4) :
    ((m.write16 p flags).write32 a errno).read16 p = flags := by
  have first : Apart p a 4 := by simpa using apart 0 (by decide)
  have next : Apart (p + 1#64) a 4 := apart 1 (by decide)
  unfold Memory.read16 Memory.read8
  rw [BitVec.add_zero,word_outside _ _ first,word_outside _ _ next]
  simp [Memory.write16, Memory.write8]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8)]
  exact BitVec.extractLsb'_eq_self

theorem copied_poll {mode : WaitPlan} {poll : SocketPoll mode} {result : PollOutput}
    (p : ProcessView) (call : State) (h : result.Matches poll)
    (apart : ∀ i < 2, Apart (call.sp + 206 + BitVec.ofNat 64 i) p.errnoAddress 4) :
    PollReply poll p call (result.apply p call) := by
  have flags := copied_flags call.mem _ _ result.flags result.errno apart
  refine ⟨⟨result.flags,result.errno,rfl⟩,?_⟩
  cases poll with
  | error errno ok => exact ⟨h.1,(read_errno_write _ _ _).trans h.2⟩
  | ready bits ok => exact ⟨h.1,flags.trans h.2⟩
  | timeout now => exact ⟨h.1,flags.trans h.2⟩
  | canceled | pending => exact False.elim h

def PollOutput.calls (r : PollOutput) (p : ProcessView) (poll receive lookup : ABICompletion) : PollCalls :=
  ⟨r.apply p,poll,receive,lookup⟩

theorem completed_poll {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} {req : ReceiveRequest}
    (e : WaitLoans s api exports process) (b : Buffers s process req)
    (layout : EndpointLayout s process)
    (tls : ∀ i < 272, Apart (savedBase s + BitVec.ofNat 64 i) process.errnoAddress 4)
    (samples : ClockSamples) (single : samples.wait s = .immediate ∨ samples.wait s = .infinite)
    (poll : SocketPoll (samples.wait s)) (r : PollOutput) (native : r.Matches poll)
    (reply : NativeReceive req) (copy : pollDest poll = 180 → NativeCopy reply)
    (wait receive lookup : ABICompletion) :
    ∃ trace out event, PollRun s api exports process samples (r.calls process wait receive lookup)
      poll reply trace out ∧ trace.length ≤ 170 ∧ ReturnedFrame s out ∧
      EventImage out.mem (s.readReg64 .x2) event ∧
      poll.finish req reply.reply = .returned event ∧
      Completion req (samples.wait s) samples.origin event ∧
      (event = .idle 0 → Expiry samples.params.scale (deadline s).toNat samples.before samples.origin) := by
  apply poll_run e samples _ poll reply single
  intro u call h space boundary
  have apart (i : Nat) (hi : i < 2) :
      Apart (call.sp + 206 + BitVec.ofNat 64 i) process.errnoAddress 4 := by
    have sp : u.sp = savedBase s := h.saved.1
    rw [boundary.stack,sp,BitVec.add_assoc]
    have a := tls (206+i) (by omega)
    rw [BitVec.ofNat_add] at a
    exact a
  have response := copied_poll process call native apart
  exact ⟨_,rfl,response,fun ok => ready_grants e b layout
    (ready_frame wait h space boundary response ok) receive reply (sender_copy _ _ (copy ok))⟩

end Discv5.ShellReceive.MacOS.ARM64
