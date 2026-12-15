import Proofs.Discv5ShellReceiveMacOSArm64Errno
import Proofs.Discv5ShellReceiveMacOSArm64Idle

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

structure IdleLoans (base stop : Address) (m : Memory) (sp event : Address) : Prop where
  image : Loaded Linked.words base m
  outside : ∀ i : Slot, sitePC base i.val ≠ stop
  separate : ∀ (n : Nat), n + 8 ≤ 24 → ∀ a, Within base (4 * Linked.words.length) a →
    ¬ Within (event + BitVec.ofNat 64 n) 8 a
  writable : m.canWrite event 24 = true
  saved : ∀ i : Fin 8, m.canRead (sp + BitVec.ofNat 64 (8 * i.val)) 8 = true

def idleBytes (m : Memory) (event value : Address) : Memory :=
  ((m.write64 event 24).write64 (event + 8) 8).write64 (event + 16) value

def exitErrno (s : State) := returnState (idleWritten (errorOutput s))

theorem exit_errno_value {base stop : Address} {s : State}
    (loans : IdleLoans base stop s.mem s.sp (s.readReg64 (.gpr 21)))
    (pc : s.pc = sitePC base 210) (live : s.status = .Running)
    (aligned : s.spAligned = true)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true) :
    ∃ trace, trace.length = 13 ∧ Segment base stop s trace (exitErrno s) ∧
      (exitErrno s).mem = idleBytes s.mem (s.readReg64 (.gpr 21))
        ((s.mem.read32 (s.readReg64 .x0)).zeroExtend 64) ∧
      (exitErrno s).readReg64 .x0 = 0 ∧ (exitErrno s).sp = s.sp + 272 := by
  have away (n : Nat) (h : n < 232) : sitePC base n ≠ stop :=
    loans.outside ⟨n, by rw [Linked.length]; exact h⟩
  obtain ⟨front, n, first, atIdle, value⟩ := errno_output_segment loans.image live pc
    (pc ▸ away 210 (by decide)) (away 211 (by decide)) readable
  obtain ⟨suffix, k, last, memory, ok⟩ := idle_return_segment (s := errorOutput s)
    loans.image live atIdle (fun i => loans.outside (idleSlot i))
    (fun i => loans.outside (returnSlot i)) loans.separate loans.writable aligned loans.saved
  refine ⟨_, ?_, first.append last, ?_, ok, (return_registers (idleWritten (errorOutput s))).2.1⟩
  · rw [List.length_append, n, k]
  · rw [value] at memory
    exact memory

def returnedError (base : Address) (exports : String → Address)
    (s : State) (abi : ABICompletion) (process : ProcessView) :=
  exitErrno (resumedErrno base exports s abi process)

theorem error_to_return {base stop : Address} {s : State} {exports : String → Address}
    (loans : IdleLoans base stop s.mem s.sp (s.readReg64 (.gpr 21)))
    (mapped : ResolvedImports (base - Linked.base) exports s.mem)
    (slide : (base - Linked.base) &&& 0xfff#64 = 0)
    (pc : s.pc = base + 836) (live : s.status = .Running)
    (aligned : s.spAligned = true) (abi : ABICompletion) (process : ProcessView)
    (readable : s.mem.canRead process.errnoAddress 4 = true) :
    let u := resumedErrno base exports s abi process
    let out := returnedError base exports s abi process
    ∃ stub tail,
      Segment base stop s [observe (invocationInstruction errnoImport) s] (beforeErrnoStub base s) ∧
      ImportedExec base (base - Linked.base) errnoImport (beforeErrnoStub base s) stub
        (atErrno base exports s) ∧ (atErrno base exports s).pc = exports "___error" ∧
      Segment base stop u tail out ∧ stub.length = 3 ∧ tail.length = 13 ∧
      out.mem = idleBytes s.mem (s.readReg64 (.gpr 21))
        ((s.mem.read32 process.errnoAddress).zeroExtend 64) ∧
      out.readReg64 .x0 = 0 ∧ out.sp = s.sp + 272 := by
  have away : s.pc ≠ stop := by
    rw [pc]
    exact loans.outside ⟨209, by rw [Linked.length]; decide⟩
  obtain ⟨stub, call, loader, n, entry, next, sp, run, arg, mem⟩ :=
    errno_native_segment loans.image mapped slide pc live away abi process
  let u := resumedErrno base exports s abi process
  have saved : u.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) := by rfl
  have permits : IdleLoans base stop u.mem u.sp (u.readReg64 (.gpr 21)) := by
    rw [saved, show u.mem = s.mem from mem, show u.sp = s.sp from sp]
    exact loans
  have grant : u.mem.canRead (u.readReg64 .x0) 4 = true := by
    rw [show u.readReg64 .x0 = _ from arg, show u.mem = _ from mem]
    exact readable
  obtain ⟨tail, k, done, bytes, status, stack⟩ := exit_errno_value permits next run aligned grant
  rw [saved, show u.mem = _ from mem, show u.readReg64 .x0 = _ from arg] at bytes
  rw [show u.sp = _ from sp] at stack
  exact ⟨stub, tail, call, loader, entry, done, n, k, bytes, status, stack⟩

end Discv5.ShellReceive.MacOS.ARM64
