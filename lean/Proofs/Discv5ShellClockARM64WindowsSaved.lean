import Proofs.Discv5ShellClockARM64WindowsEpilogue
import Proofs.Discv5ShellClockARM64WindowsChild
import Proofs.Discv5ShellClockARM64WindowsStore
import Proofs.Discv5ShellClockARM64WindowsMemory

namespace Discv5.ShellClock.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (saveOrder savedBytes saved_pair)
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

def shifted (s : State) : State := s.writeReg64 .sp (s.sp + 32#64)

theorem shifted_frame (s : State) : (Discv5.Bucket.ARM64.stack (shifted s)).base = (frame s).base := by
  change (s.sp + 32#64) - 96#64 = s.sp - 64#64
  bv_decide

theorem shifted_saved (s : State) (n : Nat) : savedBytes (shifted s) n = savedBytes s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [savedBytes, ih]
    congr 2 <;> first
      | rfl
      | (cases n with
        | zero => rfl
        | succ n => cases n with
          | zero => rfl
          | succ n => cases n with
            | zero => rfl
            | succ n => cases n with
              | zero => rfl
              | succ n => cases n <;> rfl)

theorem stack_saved_pair (s : State) (k : Nat) (inside : k < 4) :
    let m := s.mem.writeBytes (frame s).base (savedBytes s 4)
    m.read64 (Discv5.Bucket.ARM64.slot (frame s).base (2 * k)) = s.readReg64 (saveOrder k).1 ∧
    m.read64 (Discv5.Bucket.ARM64.slot (frame s).base (2 * k + 1)) = s.readReg64 (saveOrder k).2 := by
  have saved := saved_pair (shifted s) 4 (by decide) (k := k) inside
  rw [shifted_frame, shifted_saved] at saved
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> exact saved

theorem stack_words_after_child {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events t) (k : Nat) (inside : k < 4) :
    t.mem.read64 (Discv5.Bucket.ARM64.slot (frame s).base (2 * k)) = s.readReg64 (saveOrder k).1 ∧
    t.mem.read64 (Discv5.Bucket.ARM64.slot (frame s).base (2 * k + 1)) = s.readReg64 (saveOrder k).2 := by
  have saved := stack_saved_pair s k inside
  have same (j : Nat) (fit : j < 8) :
      t.mem.read64 (Discv5.Bucket.ARM64.slot (frame s).base j) =
        (s.mem.writeBytes (frame s).base (savedBytes s 4)).read64 (Discv5.Bucket.ARM64.slot (frame s).base j) := by
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro i hi
    rw [← child_memory]
    apply stack_cells_after_child entry clock done
    have bounds : 8 * j + i < (frame s).size := by
      change 8 * j + i < 64
      omega
    have atOffset := Discv5.Bucket.ARM64.offset_in entry.frameValid bounds
    simpa only [Discv5.Bucket.ARM64.slot, BitVec.ofNat_add, BitVec.add_assoc] using atOffset
  exact ⟨(same (2*k) (by omega)).trans saved.1, (same (2*k+1) (by omega)).trans saved.2⟩

theorem return_pc (s : State) : (returnState s).pc = s.mem.read64 (s.sp + 8#64) := by rfl
theorem return_stack (s : State) : (returnState s).sp = s.sp + 64#64 := by rfl
theorem return_status (s : State) : (returnState s).readReg64 .x0 = s.readReg64 (.gpr 20) := by rfl
theorem return_saved19 (s : State) : (returnState s).readReg64 (.gpr 19) = s.mem.read64 (s.sp + 16#64) := by rfl
theorem return_saved20 (s : State) : (returnState s).readReg64 (.gpr 20) = s.mem.read64 (s.sp + 24#64) := by
  change s.mem.read64 (s.sp + 16#64 + 8#64) = _
  rw [BitVec.add_assoc]
  rfl
theorem return_saved21 (s : State) : (returnState s).readReg64 (.gpr 21) = s.mem.read64 (s.sp + 32#64) := by rfl
theorem return_saved22 (s : State) : (returnState s).readReg64 (.gpr 22) = s.mem.read64 (s.sp + 40#64) := by
  change s.mem.read64 (s.sp + 32#64 + 8#64) = _
  rw [BitVec.add_assoc]
  rfl
theorem return_saved23 (s : State) : (returnState s).readReg64 (.gpr 23) = s.mem.read64 (s.sp + 48#64) := by rfl
theorem return_saved24 (s : State) : (returnState s).readReg64 (.gpr 24) = s.mem.read64 (s.sp + 56#64) := by
  change s.mem.read64 (s.sp + 48#64 + 8#64) = _
  rw [BitVec.add_assoc]
  rfl
theorem return_saved29 (s : State) : (returnState s).readReg64 (.gpr 29) = s.mem.read64 s.sp := by rfl

theorem restore_properties {s current : State}
    (stack : current.sp = (frame s).base)
    (saved : ∀ k < 4,
      current.mem.read64 (Discv5.Bucket.ARM64.slot (frame s).base (2 * k)) = s.readReg64 (saveOrder k).1 ∧
      current.mem.read64 (Discv5.Bucket.ARM64.slot (frame s).base (2 * k + 1)) = s.readReg64 (saveOrder k).2) :
    (returnState current).pc = continuation s ∧ (returnState current).sp = s.sp ∧
    (returnState current).readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    (returnState current).readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
    (returnState current).readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
    (returnState current).readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    (returnState current).readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    (returnState current).readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
    (returnState current).readReg64 (.gpr 29) = s.readReg64 (.gpr 29) := by
  have p0 := saved 0 (by decide)
  have p1 := saved 1 (by decide)
  have p2 := saved 2 (by decide)
  have p3 := saved 3 (by decide)
  simp [Discv5.Bucket.ARM64.slot, saveOrder] at p0 p1 p2 p3
  rw [return_pc, return_stack, return_saved19, return_saved20, return_saved21,
    return_saved22, return_saved23, return_saved24, return_saved29, stack]
  change (current.mem.read64 ((frame s).base + 8#64) = s.readReg64 .lr) ∧ _
  have sp : (frame s).base + 64#64 = s.sp := by
    change s.sp - 64#64 + 64#64 = s.sp
    exact BitVec.sub_add_cancel _ _
  exact ⟨p0.2, sp, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p0.1⟩

theorem return_vregs (s : State) : (returnState s).vregs = s.vregs := by rfl

set_option linter.unusedSimpArgs false in
theorem return_other_register (s : State) (r : BitVec 5)
    (h0 : r ≠ 0#5) (h19 : r ≠ 19#5) (h20 : r ≠ 20#5) (h21 : r ≠ 21#5)
    (h22 : r ≠ 22#5) (h23 : r ≠ 23#5) (h24 : r ≠ 24#5)
    (h29 : r ≠ 29#5) (h30 : r ≠ 30#5) :
    (returnState s).regs.read r = s.regs.read r := by
  simp [returnState, restoreLink, restore19, restore21, restore23, statusOut, Discv5.Bucket.ARM64.loadPair,
    State.setPC, State.advancePC, State.writeReg64, RegFile.read, RegFile.write,
    h0, h19, h20, h21, h22, h23, h24, h29, h30]

theorem stack_cells_after_tick {clockAPI rngAPI : Address} {initial current : State} (entry : Entry clockAPI rngAPI initial)
    (pointer : current.readReg64 (.gpr 19) = destination initial) :
    ∀ a, (frame initial).Contains a → (timestampStored current).mem.cells a = current.mem.cells a := by
  intro a inStack
  have apart : ¬ Discv5.ShellSockaddr.ARM64.Within (destination initial) 8 a := by
    rintro ⟨i, hi, eq⟩
    have inTick : (tick initial).Contains a := by
      rw [eq]
      apply Discv5.Bucket.ARM64.offset_in entry.tickValid
      change i < 40
      omega
    exact entry.tickFrameApart a inTick inStack
  change (current.mem.write64 (current.readReg64 (.gpr 19)) (current.readReg64 .x0)).cells a = _
  rw [pointer]
  exact Discv5.Bucket.ARM64.write64_outside _ _ _ _ apart

theorem stack_cells_after_random {clockAPI rngAPI : Address} {initial current : State} (entry : Entry clockAPI rngAPI initial)
    (reply : RandomCompletion)
    (pointer : current.readReg64 .x1 = destination initial + 8#64) :
    ∀ a, (frame initial).Contains a →
      (randomMemory reply current.mem (current.readReg64 .x1)).cells a = current.mem.cells a := by
  intro a inStack
  apply (random_memory_frame reply (current.readReg64 .x1) current.mem).1
  rintro ⟨i, hi, eq⟩
  have inTick : (tick initial).Contains a := by
    rw [eq, pointer, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply Discv5.Bucket.ARM64.offset_in entry.tickValid
    change 8 + i < 40
    omega
  exact entry.tickFrameApart a inTick inStack

end Discv5.ShellClock.ARM64.Windows
