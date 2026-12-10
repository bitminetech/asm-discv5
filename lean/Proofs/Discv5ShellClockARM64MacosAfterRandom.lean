import Proofs.Discv5ShellClockARM64MacosRandomRun
import Proofs.Discv5ShellClockARM64MacosSaved

namespace Discv5.ShellClock.ARM64.Macos
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem ready_pointer {s child : State} (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) child) :
    (callRandom s child).readReg64 .x0 = destination s + 8#64 := by
  change (randomReady (storedTime s child)).readReg64 .x0 = _
  rw [(random_arguments (storedTime s child)).1]
  change child.readReg64 (.gpr 19) + 8#64 = _
  rw [(child_saved_registers abi).2.1]

theorem imported_memory (base api : Address) (u : State) :
    (importedCall base api u).mem = u.mem := by rfl

theorem imported_pointer (base api : Address) (u : State) :
    (importedCall base api u).readReg64 .x0 = u.readReg64 .x0 := by rfl

theorem call_random_memory (s child : State) :
    (callRandom s child).mem = (storedTime s child).mem := by rfl

theorem after_random_memory (s child : State) (rngAPI : Address) (random : RandomCompletion) :
    (afterRandom s child rngAPI random).mem =
      randomMemory random (storedTime s child).mem ((callRandom s child).readReg64 .x0) := by
  change randomMemory random (importedCall s.pc rngAPI (callRandom s child)).mem
    ((importedCall s.pc rngAPI (callRandom s child)).readReg64 .x0) = _
  rw [imported_memory, imported_pointer, call_random_memory]


theorem code_cells_after_store {clockAPI rngAPI : Address} {s child : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .macos (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events child) (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) child) :
    ∀ a, (code s).Contains a → (storedTime s child).mem.cells a = s.mem.cells a :=
  region_cells_after_store entry clock done abi (entry.stable (frame s) (by simp)).1
    (entry.stable (childFrame s) (by simp)).1 (entry.stable (tick s) (by simp)).1

theorem after_random_image {clockAPI rngAPI : Address} {s child : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion)
    {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .macos (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events child) (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) child) :
    Loaded words s.pc (afterRandom s child rngAPI random).mem := by
  apply image_from_code_cells entry
  intro a inCode
  have apart : ¬ Discv5.ShellSockaddr.ARM64.Within (destination s + 8#64) 32 a := by
    rintro ⟨i, hi, eq⟩
    have inTick : (tick s).Contains a := by
      rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply Discv5.Bucket.ARM64.offset_in entry.tickValid
      change 8 + i < 40
      omega
    exact (entry.stable (tick s) (by simp)).1 a inCode inTick
  rw [after_random_memory]
  rw [ready_pointer abi]
  exact ((random_memory_frame random (destination s + 8#64) (storedTime s child).mem).1 a apart).trans
    (code_cells_after_store entry clock done abi a inCode)

theorem after_random_status (s child : State) (rngAPI : Address) (random : RandomCompletion) :
    (afterRandom s child rngAPI random).readReg .W32 .x0 = random.status.zeroExtend 64 := by
  change ((random.status.zeroExtend 64).truncate 32).zeroExtend 64 = _
  simp

theorem after_random_pc (s child : State) (rngAPI : Address) (random : RandomCompletion) :
    (afterRandom s child rngAPI random).pc = sitePC s.pc 13 := by rfl

theorem after_random_live {s child : State} (rngAPI : Address) (random : RandomCompletion)
    (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) child) :
    (afterRandom s child rngAPI random).status = .Running := abi.2.1
end Discv5.ShellClock.ARM64.Macos
