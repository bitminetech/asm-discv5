import ImportedProofs.Discv5ENRDecode.RISCV64.Scalar
import Proofs.HMACSHA256.ARM64Memory

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.HMACSHA256.ARM64 (writeWords)

variable {linked : LinkedImage} {s t : CPU} {xs ys : Code}

theorem run_append (s : CPU) (xs ys : Code) :
    runCode s (xs ++ ys) = runCode (runCode s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a _ ih => cases a; simp only [List.cons_append, runCode, ih]

theorem enabled_append (left : Enabled linked s xs) (right : Enabled linked (runCode s xs) ys) :
    Enabled linked s (xs ++ ys) := by
  induction xs generalizing s with
  | nil => exact right
  | cons a _ ih =>
    cases a
    exact ⟨left.1, left.2.1, left.2.2.1, ih left.2.2.2 right⟩

theorem events_append (s : CPU) (xs ys : Code) :
    codeEvents s (xs ++ ys) = codeEvents s xs ++ codeEvents (runCode s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a _ ih =>
    cases a
    simp only [List.cons_append, codeEvents, runCode, ih, List.append_assoc]

def saveRegisters : List Reg := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
def slot (i : Nat) : Addr := BitVec.ofNat 64 (8 * i)
def savedWord (s : CPU) (i : Nat) := s.reg saveRegisters[i]!
def saveMemory (s : CPU) := writeWords s.mem (frameBase s) (savedWord s) 13
def saveRow (i : Nat) : Nat × LocalOp :=
  (2 + 2 * i, .scalar 2 (.store .double saveRegisters[i]! 2 (slot i)))
def firstRows (n : Nat) := (List.range n).map saveRow

theorem save_rows (linked : LinkedImage) : Block.at2.code linked = firstRows 13 := by
  cases linked <;> decide +kernel

def saved (s : CPU) (n : Nat) : CPU :=
  ((entered s).advance (2*n)).write (writeWords s.mem (frameBase s) (savedWord s) n)

theorem save_step (s : CPU) (n : Nat) (fit : n < 13) :
    (saveRow n).2.step (saved s n) = saved s (n+1) := by
  have other : saveRegisters[n]! ≠ (2 : Reg) := by interval_cases n <;> decide +kernel
  simp only [saveRow, scalar_step, Instruction.step, saved, entered, Width.store, writeWords,
    reg_write, reg_advance, reg_put, memory_write, slot, savedWord]
  simp only [if_neg other, show (2 : Reg) ≠ 0 from by decide]
  simp [CPU.advance, CPU.write, BitVec.ofNat_add, Nat.mul_add, BitVec.add_assoc]
  split
  next h => rw [h]; rfl
  next _ => rfl

theorem save_run (s : CPU) (n : Nat) (fit : n ≤ 13) :
    runCode (entered s) (firstRows n) = saved s n := by
  induction n with
  | zero =>
    simp [firstRows, runCode, saved, writeWords, CPU.write, CPU.advance, entered, memory_put]
    cases s; rfl
  | succ n ih =>
    rw [show firstRows (n+1) = firstRows n ++ [saveRow n] by
      simp [firstRows, List.range_succ], run_append, ih (by omega)]
    exact save_step s n fit


def FrameAccess (s : CPU) (m : Memory) (act : Addr → Width → Access) : Prop :=
  ∀ i, i < 13 → (act (frameBase s + slot i) .double).permitted m = true

theorem saved_pc (n : Nat) (pc : s.pc = linkedAddress linked) :
    (saved s n).pc = linkedAddress linked + BitVec.ofNat 64 (2 + 2 * n) := by
  simp [saved, entered, pc, BitVec.ofNat_add, BitVec.add_assoc]

theorem saved_sp (s : CPU) (n : Nat) : (saved s n).reg 2 = frameBase s := by
  simp (config := {decide := true}) [saved, entered, reg_write, reg_advance, reg_put]

theorem save_ready (n : Nat) (fit : n ≤ 13) (pc : s.pc = linkedAddress linked)
    (w : FrameAccess s s.mem .write) : Enabled linked (entered s) (firstRows n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    rw [show firstRows (n+1) = firstRows n ++ [saveRow n] by simp [firstRows, List.range_succ]]
    apply enabled_append (ih (by omega))
    rw [save_run s n (by omega)]
    refine ⟨saved_pc n pc, trivial, ?_, trivial⟩
    have ok := w n fit
    simp only [scalar_data, Op.accesses, List.mem_singleton, saved_sp]
    intro a ha
    subst a
    simpa only [saved, memory_write, Access.permitted, Crypto.HMACSHA256.ARM64.writeWords_canWrite]
      using ok

theorem save (h : Resident linked s) (pc : s.pc = linkedAddress linked)
    (w : FrameAccess s s.mem .write) : Executed linked (entered s) .at2 (saved s 13) := by
  have ready := save_ready 13 (by decide) pc w
  rw [← save_rows linked] at ready
  have done := execute_block _ (enter h pc).loaded ready
  unfold Block.out at done
  rw [save_rows, save_run _ _ (by decide)] at done
  exact done


theorem save_events (n : Nat) (fit : n ≤ 13) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    codeEvents (entered s) (firstRows n) = codeEvents (entered t) (firstRows n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show firstRows (n+1) = firstRows n ++ [saveRow n] by simp [firstRows, List.range_succ],
      events_append, events_append, save_run s n (by omega), save_run t n (by omega), ih (by omega)]
    have same : (saved s n).pc = (saved t n).pc := by simp [saved, entered, pc]
    simp only [saveRow, codeEvents, scalar_data, Op.accesses, saved_sp, same, frameBase, sp]

theorem save_trace (linked : LinkedImage) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    Block.at0.trace linked s ++ Block.at2.trace linked (entered s) =
    Block.at0.trace linked t ++ Block.at2.trace linked (entered t) := by
  simp only [Block.trace, save_rows, save_events 13 (by decide) pc sp]
  simp [Block.code, codeEvents, scalar_data, Op.accesses, pc]

end Discv5.ENRDecode.RISCV64
