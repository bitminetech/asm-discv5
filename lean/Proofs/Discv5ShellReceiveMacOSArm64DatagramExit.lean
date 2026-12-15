import Proofs.Discv5ShellReceiveMacOSArm64DatagramRun

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (ReceiveRequest packetCapacity senderCapacity)

structure ReceiveLoans (base stop : Address) (exports : String → Address)
    (process : ProcessView) (s : State) : Prop where
  exit : ErrorLoans base stop exports process s.sp (s.readReg64 (.gpr 21)) s.mem
  aligned : s.spAligned = true
  length : s.mem.canWrite (s.sp + 192) 4 = true
  socket : s.mem.canRead (s.readReg64 (.gpr 19)) 8 = true
  distinct : ∀ i < 4, Apart (s.sp + 192 + BitVec.ofNat 64 i) (s.readReg64 (.gpr 19)) 8
  payload : WritableSpan base (s.readReg64 (.gpr 21) + 56) packetCapacity
  sender : WritableSpan base (s.sp + 64) senderCapacity
  size : WritableSpan base (s.sp + 192) 4
  errno : WritableSpan base process.errnoAddress 4

variable {base stop : Address} {s : State} {exports : String → Address}
    {process : ProcessView}

theorem ReceiveLoans.preserved (loans : ReceiveLoans base stop exports process s) :
    (senderLengthStore s).mem.read64 (s.readReg64 (.gpr 19)) = s.mem.read64 (s.readReg64 (.gpr 19)) ∧
    (senderLengthStore s).mem.canRead (s.readReg64 (.gpr 19)) 8 = true := by
  change (s.mem.write32 (s.sp + 192) 128).read64 _ = _ ∧
    (s.mem.write32 (s.sp + 192) 128).canRead _ _ = _
  unfold Memory.write32
  constructor
  · rw [patch_read64 _ _ _ _ (loans.distinct 3 (by decide)),
        patch_read64 _ _ _ _ (loans.distinct 2 (by decide)),
        patch_read64 _ _ _ _ (loans.distinct 1 (by decide)),
        patch_read64 _ _ _ _ (loans.distinct 0 (by decide))]
  · rw [patch_readable _ _ _ _ _ (loans.distinct 3 (by decide)),
        patch_readable _ _ _ _ _ (loans.distinct 2 (by decide)),
        patch_readable _ _ _ _ _ (loans.distinct 1 (by decide)),
        patch_readable _ _ _ _ _ (loans.distinct 0 (by decide))]
    exact loans.socket

def receiveFD (s : State) : UInt32 :=
  UInt32.ofBitVec ((s.mem.read64 (s.readReg64 (.gpr 19))).truncate 32)

theorem receive_setup (loans : ReceiveLoans base stop exports process s)
    (live : s.status = .Running) (pc : s.pc = base + 720) :
    let t := datagramState s 8
    ∃ trace, Segment base stop s trace t ∧ trace.length = 8 ∧ t.pc = base + 752 ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
      ErrorLoans base stop exports process t.sp (t.readReg64 (.gpr 21)) t.mem ∧
      Copyout base t process ∧ request (.common .receive) (atReceive base exports t) =
        .common (.datagram (receiveFD s) (s.readReg64 (.gpr 21) + 56) 1280 128
          (s.sp + 64) (s.sp + 192)) := by
  have after := loans.exit.word loans.size 128
  have block := datagram_block live (show s.pc = sitePC base 180 from pc)
    loans.aligned loans.length loans.preserved.2 loans.exit.idle.image after.idle.image
  obtain ⟨tr, size, run, atCall, active⟩ := block.run loans.exit.idle.outside 8 (by decide)
  refine ⟨tr, run, size, atCall, active, rfl, rfl, after,
    ⟨loans.payload, loans.sender, loans.size, loans.errno⟩, ?_⟩
  rw [receive_request_at_export]
  unfold receiveFD
  rw [← loans.preserved.1]
  rfl

open Discv5.ShellReceive (received Event validError)

/-- From the datagram dispatch to the restored caller after a native error.
    The platform supplies arbitrary caller-saved registers on both returns. -/
theorem datagram_failure {req : ReceiveRequest} (reply : NativeReceive req)
    (loans : ReceiveLoans base stop exports process s)
    (live : s.status = .Running) (pc : s.pc = base + 720)
    (slide : (base - Linked.base) &&& 0xfff#64 = 0)
    (fd : receiveFD s = req.socket.descriptor.toUInt32)
    (size : req.capacity = packetCapacity) (addressSize : req.addressCapacity = senderCapacity)
    (abi lookup : ABICompletion) {errno writes} (failed : reply.reply = .failed errno writes) :
    let t := datagramState s 8
    let u := completedReceive base exports process t abi reply
    let v := atFailure base exports process t abi reply
    let out := returnedError base exports v lookup process
    ∃ front first second tail,
      Segment base stop s front (beforeReceiveStub base t) ∧
      ImportedExec base (base - Linked.base) receiveImport (beforeReceiveStub base t) first
        (atReceive base exports t) ∧ (atReceive base exports t).pc = exports "_recvfrom" ∧
      request (.common .receive) (atReceive base exports t) = .common (.datagram
        req.socket.descriptor.toUInt32 (s.readReg64 (.gpr 21) + 56) req.capacity 128
        (s.sp + 64) (s.sp + 192)) ∧
      (atReceive base exports t).mem.read32 (s.sp + 192) = BitVec.ofNat 32 req.addressCapacity ∧
      Segment base stop u [observe receiveSign u, observe (invocationInstruction errnoImport) v]
        (beforeErrnoStub base v) ∧
      ImportedExec base (base - Linked.base) errnoImport (beforeErrnoStub base v) second
        (atErrno base exports v) ∧ (atErrno base exports v).pc = exports "___error" ∧
      Segment base stop (resumedErrno base exports v lookup process) tail out ∧
      front.length + first.length + 2 + second.length + tail.length = 30 ∧
      received .macos req reply.reply = .idle (UInt64.ofNat errno.toNat) ∧
      validError .macos errno ∧
      out.mem = idleBytes (receiveReturn process t reply).memory (s.readReg64 (.gpr 21))
        (errno.toBitVec.zeroExtend 64) ∧ out.readReg64 .x0 = 0 ∧ out.sp = s.sp + 272 := by
  obtain ⟨prefixTrace, prefixRun, steps, site, active, stack, event, grants, copyout, args⟩ :=
    receive_setup loans live pc
  have post := failed_copyout reply failed grants copyout
  obtain ⟨first, second, tail, call, enter, target, fetch, pointer, name, done, n, k, m,
    header, status, restored⟩ := receive_failed_exit abi lookup errno failed grants.idle.image
      grants.imports slide site active loans.aligned post.idle post.imports post.readable
  refine ⟨_, first, second, tail, prefixRun.append call, enter, target, ?_, ?_, fetch,
    pointer, name, done, ?_, ?_, ?_, header, status, restored⟩
  · rw [args, fd, size]; rfl
  · rw [addressSize]
    exact read_errno_write s.mem (s.sp + 192) 128
  · rw [List.length_append, steps, n, k, m]
    rfl
  · rw [failed]; rfl
  · have valid := reply.accepted
    rw [failed] at valid
    exact valid.1

end Discv5.ShellReceive.MacOS.ARM64
