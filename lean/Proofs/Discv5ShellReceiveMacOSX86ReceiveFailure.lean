import Proofs.Discv5ShellReceiveMacOSX86CopyoutFrame

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellReceive (ReceiveRequest received validError)
open Discv5.ShellClose.X86_64.MacOS (ripJump)

def errorBranch (s u : Cpu) : Cpu := (testRet u .q .rax 3).setRip (s.rip + 866)

structure ReceiveLoans (s u : Cpu) (process : ProcessView) (exports : String → Val) : Prop where
  stable : Stable s exports u.mem
  sp : u.regs.rsp = s.regs.rsp - 264
  code : TextApart s.rip u.regs.r12
  stack : StackApart s u.regs.r12
  outside : ReturnOutside s
  valid : canonical (continuation s) = true
  target : canonical (rebaseAddress s.rip receiveImport.trampoline) = true
  errnoTarget : canonical (rebaseAddress s.rip errnoImport.trampoline) = true
  landing : canonical (s.rip + 866) = true
  imports : ImportDisjoint s.rip (u.regs.rsp - 8)
  link : LinkApart s (u.regs.rsp - 8) process.errnoAddress
  buffers : Excludes s (ReceiveApart u process)

theorem receive_failed_exit {s u : Cpu} {process : ProcessView} {exports : String → Val}
    {req : ReceiveRequest} (loans : ReceiveLoans s u process exports)
    (live : u.ms = none) (pc : u.rip = s.rip + 783)
    (volatile lookup : NativeVolatile) (reply : NativeReceive req)
    {errno writes} (failed : reply.reply = .failed errno writes) :
    let stop := continuation s
    let t := completedReceive exports process u volatile reply
    let v := errorBranch s t
    let out := returnedError s v exports process lookup
    ∃ front tail,
      Segment s.rip stop u [observe u (importedCall receiveImport)] (beforeReceiveStub u) ∧
      ImportedExec s.rip receiveImport (beforeReceiveStub u)
        [observe (beforeReceiveStub u) (ripJump (receiveImport.lazyPointer - (receiveImport.trampoline + 6)))]
        (atReceive exports u) ∧ (atReceive exports u).rip = exports "_recvfrom" ∧
      Segment s.rip stop t front (beforeErrnoStub v) ∧
      ImportedExec s.rip errnoImport (beforeErrnoStub v)
        [observe (beforeErrnoStub v) (ripJump (errnoImport.lazyPointer - (errnoImport.trampoline + 6)))]
        (atErrno exports v) ∧ (atErrno exports v).rip = exports "___error" ∧
      Segment s.rip stop (completedErrno exports process v lookup) tail out ∧
      front.length = 3 ∧ tail.length = 13 ∧ Restored s out ∧
      received .macos req reply.reply = .idle (UInt64.ofNat errno.toNat) ∧ validError .macos errno ∧
      out.mem = idleMemory ((receiveReturn process (atReceive exports u) reply).memory.writeSize
        .q (u.regs.rsp - 8) (importLink s.rip errnoImport)) u.regs.r12 (errno.toBitVec.zeroExtend 64) := by
  have away : u.rip ≠ continuation s := by
    rw [pc, show s.rip + 783 = pcAt s.rip 153 by
      rw [pcAt, show offset 153 = 783 by decide +kernel]; rfl]
    apply loans.outside
  obtain ⟨call, stub, dest, next, stack, active, value, memory⟩ :=
    receive_native_segment loans.stable.image loans.stable.imports loans.target loans.imports
      pc live away process volatile reply
  let t := completedReceive exports process u volatile reply
  let v := errorBranch s t
  have post : Stable s exports t.mem := by
    rw [show t.mem = _ from memory]
    exact receive_failed_stable loans.stable loans.buffers live pc loans.target reply failed
  have negative : t.regs.rax.msb = true := by
    rw [show t.regs.rax = _ from value, receive_error_sign reply errno failed]
  obtain ⟨trace, len, branch⟩ := negative_result_segment (s := t) active post.image next
    (loans.outside 154) (loans.outside 155) loans.landing negative
  have event : v.regs.r12 = u.regs.r12 :=
    (receive_api_state (exports := exports) live pc loans.target).2.2.2.2
  have rsp : v.regs.rsp = u.regs.rsp := stack
  have mem : v.mem = _ := memory
  have read : v.mem.readSize .d process.errnoAddress = errno.toBitVec.zeroExtend 64 := by
    rw [mem]
    exact failed_receive_errno process _ reply errno failed
  obtain ⟨tail, lookupCall, enter, name, k, done, restored, bytes⟩ :=
    error_to_return (s := s) (u := v) rfl active (rsp.trans loans.sp) post.image loans.outside
      (by rw [event]; exact loans.code) (by rw [event]; exact loans.stack)
      post.saved loans.valid post.imports loans.errnoTarget (by rw [rsp]; exact loans.imports)
      process lookup (by rw [rsp]; exact loans.link) errno read
  rw [mem, rsp, event] at bytes
  refine ⟨_, tail, call, stub, dest, branch.append lookupCall, enter, name, done,
    ?_, k, restored, ?_, ?_, bytes⟩
  · rw [List.length_append, len]; rfl
  · rw [failed]; rfl
  · have accepted := reply.accepted
    rw [failed] at accepted
    exact accepted.1

end Discv5.ShellReceive.MacOS.X86_64
