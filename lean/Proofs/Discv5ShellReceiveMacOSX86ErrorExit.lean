import Proofs.Discv5ShellReceiveMacOSX86Errno
import Proofs.Discv5ShellReceiveMacOSX86IdleRun

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.Bucket.X86_64 (read_word_unchanged)
open Discv5.ShellClose.X86_64.MacOS (ripJump)

def errorFetched (u : Cpu) := step loadErrno u

theorem errno_exit {s u : Cpu}
    (pc : u.rip = pcAt s.rip 175) (live : u.ms = none)
    (sp : u.regs.rsp = s.regs.rsp - 264)
    (image : loaded u.mem s.rip linkedBody) (outside : ReturnOutside s)
    (textFree : TextApart s.rip u.regs.r12) (stackFree : StackApart s u.regs.r12)
    (saved : SavedFrame s u.mem) (valid : canonical (continuation s) = true)
    (code : UInt32) (read : u.mem.readSize .d u.regs.rax = code.toBitVec.zeroExtend 64) :
    let out := returned s (epilogueState (idleWritten (errorFetched u)))
    ∃ trace, trace.length = 13 ∧ Segment s.rip (continuation s) u trace out ∧
      Restored s out ∧ out.mem = idleMemory u.mem u.regs.r12 (code.toBitVec.zeroExtend 64) := by
  have first := actual_step live (pc ▸ outside 175) image 175 pc
  rw [show instruction 175 = loadErrno by decide +kernel] at first
  have effect := load_errno_execution u live code read
  let v := errorFetched u
  have next : v.rip = pcAt s.rip 176 := by
    unfold v errorFetched
    rw [effect]
    change u.rip + 3 = _
    rw [pc, pcAt, pcAt, show offset 175 = 871 by decide +kernel,
      show offset 176 = 874 by decide +kernel, BitVec.add_assoc]
    rfl
  have memory : v.mem = u.mem := by unfold v errorFetched; rw [effect]
  have event : v.regs.r12 = u.regs.r12 := by unfold v errorFetched; rw [effect]
  have word : v.regs.r13 = code.toBitVec.zeroExtend 64 := by unfold v errorFetched; rw [effect]
  obtain ⟨tail, n, run, done, bytes⟩ := idle_return next
    (by unfold v errorFetched; rw [effect]; exact sp)
    (by unfold v errorFetched; rw [effect]; exact live) (by rwa [memory]) outside
    (by rwa [event]) (by rwa [event]) (by rwa [memory]) valid
  rw [memory, event, word] at bytes
  refine ⟨_, ?_, first.append run, done, bytes⟩
  rw [List.length_append, n]; rfl

structure LinkApart (s : Cpu) (p tls : Val) : Prop where
  text : ∀ i < linkedBody.length, WordApart p (s.rip + BitVec.ofNat 64 i)
  saved : ∀ slot ≤ 6, ∀ j < 8, WordApart p (spillAddress s slot + BitVec.ofNat 64 j)
  errno : ∀ j < 4, WordApart p (tls + BitVec.ofNat 64 j)

theorem LinkApart.preserves {s : Cpu} {m : Mem} {p tls : Val} (apart : LinkApart s p tls)
    (loadedBefore : loaded m s.rip linkedBody) (saved : SavedFrame s m) (value : Val) :
    let after := m.writeSize .q p value
    loaded after s.rip linkedBody ∧ SavedFrame s after ∧
      after.readSize .d tls = m.readSize .d tls := by
  have preserved (slot : Nat) (fit : slot ≤ 6) :
      (m.writeSize .q p value).readSize .q (spillAddress s slot) =
        m.readSize .q (spillAddress s slot) :=
    read_word_unchanged _ fun i hi => (apart.saved slot fit i hi).read m value
  have link := preserved 0 (by decide)
  rw [show spillAddress s 0 = s.regs.rsp by simp [spillAddress]] at link
  refine ⟨fun i hi => ((apart.text i hi).read m value).trans (loadedBefore i hi),
    ⟨link.trans saved.link, fun k hk => (preserved _ hk).trans (saved.regs k hk)⟩, ?_⟩
  exact Mem.readN_congr _ _ _ 4 fun i hi => (apart.errno i hi).read m value

def returnedError (s u : Cpu) (exports : String → Val) (process : ProcessView)
    (volatile : NativeVolatile) :=
  returned s (epilogueState (idleWritten (errorFetched (completedErrno exports process u volatile))))

theorem error_to_return {s u : Cpu} {exports : String → Val}
    (pc : u.rip = s.rip + 866) (live : u.ms = none)
    (sp : u.regs.rsp = s.regs.rsp - 264)
    (image : loaded u.mem s.rip linkedBody) (outside : ReturnOutside s)
    (textFree : TextApart s.rip u.regs.r12) (stackFree : StackApart s u.regs.r12)
    (saved : SavedFrame s u.mem) (valid : canonical (continuation s) = true)
    (mapped : ResolvedImports s.rip exports u.mem)
    (target : canonical (rebaseAddress s.rip errnoImport.trampoline) = true)
    (disjoint : ImportDisjoint s.rip (u.regs.rsp - 8))
    (process : ProcessView) (volatile : NativeVolatile)
    (apart : LinkApart s (u.regs.rsp - 8) process.errnoAddress)
    (code : UInt32) (read : u.mem.readSize .d process.errnoAddress = code.toBitVec.zeroExtend 64) :
    let resumed := completedErrno exports process u volatile
    let out := returnedError s u exports process volatile
    ∃ trace,
      Segment s.rip (continuation s) u [observe u (importedCall errnoImport)] (beforeErrnoStub u) ∧
      ImportedExec s.rip errnoImport (beforeErrnoStub u)
        [observe (beforeErrnoStub u) (ripJump (errnoImport.lazyPointer - (errnoImport.trampoline + 6)))]
        (atErrno exports u) ∧
      (atErrno exports u).rip = exports "___error" ∧
      trace.length = 13 ∧ Segment s.rip (continuation s) resumed trace out ∧ Restored s out ∧
      out.mem = idleMemory (u.mem.writeSize .q (u.regs.rsp - 8) (importLink s.rip errnoImport))
        u.regs.r12 (code.toBitVec.zeroExtend 64) := by
  have away : u.rip ≠ continuation s := by
    rw [pc, show s.rip + 866 = pcAt s.rip 174 by
      rw [pcAt, show offset 174 = 866 by decide +kernel]; rfl]
    apply outside
  obtain ⟨call, stub, dest, next, restored, active, rax, memory⟩ :=
    errno_native_segment image mapped target disjoint pc live away process volatile
  let t := completedErrno exports process u volatile
  have written : t.mem = u.mem.writeSize .q (u.regs.rsp - 8) (importLink s.rip errnoImport) := by
    rw [show t.mem = _ from memory, atErrno, beforeErrnoStub,
        import_execution s.rip errnoImport u live pc target]
    rfl
  have event : t.regs.r12 = u.regs.r12 := by
    unfold t completedErrno atErrno beforeErrnoStub
    rw [import_execution s.rip errnoImport u live pc target]
    rfl
  obtain ⟨mappedAfter, savedAfter, same⟩ := apart.preserves image saved (importLink s.rip errnoImport)
  have word : t.mem.readSize .d t.regs.rax = code.toBitVec.zeroExtend 64 := by
    rw [written, show t.regs.rax = _ from rax, same, read]
  obtain ⟨trace, len, run, done, bytes⟩ := errno_exit (s := s) (u := t) next active
    (restored.trans sp) (by rwa [written]) outside (by rwa [event]) (by rwa [event])
    (by rwa [written]) valid code word
  rw [written, event] at bytes
  exact ⟨trace, call, stub, dest, len, run, done, bytes⟩

end Discv5.ShellReceive.MacOS.X86_64
