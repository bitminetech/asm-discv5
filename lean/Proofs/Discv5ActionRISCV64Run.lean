import Proofs.Discv5ActionRISCV64Deterministic

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access savedGpr saved_put pushState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def firstTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  pushTrace p s base 13 ++ headerTrace p s base ++ [plain base 20, plain base 21, plain base 22, plain base 23]

def canonicalTrace (p : Placement) (s : Machine) (base : Address) : Transcript :=
  if size s ≤ available p s then
    .appended (firstTrace p s base ++ reserveTrace p s base) (childTrace p s base)
      (emitTrace p s base ++ returnTrace s base)
  else .rejected (firstTrace p s base ++ returnTrace s base)

theorem prelude {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base) :
    Replay base (link s) s (firstTrace p s base) (afterCapacity p s base) ∧
    Frame p s (afterCapacity p s base) := by
  have push := prologue entry 13 (by decide)
  obtain ⟨loaded, e⟩ := read_headers entry
  obtain ⟨arithmetic, a⟩ := tested_capacity entry e
  obtain ⟨branch, f⟩ := capacity_branch entry a
  exact ⟨(push.append loaded).append (arithmetic.append branch), f⟩

theorem return_pc (s u : Machine) (base : Address) :
    (returned s u base).regs.get? .PC = some (link s) := read_put _ _ _

theorem return_result (s u : Machine) (base : Address) :
    (returned s u base).regs.get? .x10 = u.regs.get? .x10 := by
  simp only [returned, restacked, intoReg, advance, Gpr.write]
  repeat rw [read_put_other _ _ _ _ (by decide)]
  exact restored_keep s u base 13 .x10 (.inr rfl)

theorem return_memory (s u : Machine) (base : Address) : (returned s u base).mem = u.mem :=
  restored_mem s u base 13

theorem abi_restored {p : Placement} {extent : Nat} {s u : Machine} {base : Address}
    (entry : Entry p extent s base) :
    (returned s u base).regs.get? .x2 = s.regs.get? .x2 ∧
      ∀ i < 13, savedGpr (returned s u base) i = savedGpr s i := by
  refine ⟨?_, ?_⟩
  · simp only [returned, restacked, intoReg, Gpr.write, advance]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put, entry.stackReg]
  · intro i hi
    unfold returned
    rw [saved_put .PC _ _ (.inl rfl), saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact restacked_saved entry i hi

theorem emitted_result (p : Placement) (s u : Machine) (base : Address) :
    (emitted p s base u).regs.get? .x10 = some (output p s) := by
  simp only [emitted, intoReg, Gpr.write]
  rw [read_put_other _ _ _ _ (by decide), read_put]

theorem rejected_result (p : Placement) (s : Machine) (base : Address) :
    (afterCapacity p s base).regs.get? .x10 = some 0 := by
  simp only [afterCapacity, testState, intoReg, Gpr.write, advance]
  repeat rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem successful_run {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (callee : Equal Discv5.Zero.RISCV64.requirements) (entry : Entry p extent s base) (fits : size s ≤ available p s) :
    ∃ v, Frame p s (entered p s base) ∧
      Discv5.Zero.RISCV64.Completed (target base) (entered p s base) v (childTrace p s base) ∧
      Completed base s (returned s (emitted p s base v) base) (canonicalTrace p s base) ∧
      Frame p s (returned s (emitted p s base v) base) := by
  obtain ⟨first, frame⟩ := prelude entry
  obtain ⟨invoke, enteredFrame⟩ := reserve_action entry frame fits
  obtain ⟨v, ran⟩ := child_run entry enteredFrame fits
  obtain ⟨emit, finishFrame⟩ := emit_record callee entry enteredFrame fits ran
  have ready := appended_ready callee entry enteredFrame fits ran finishFrame
  obtain ⟨back, final⟩ := return_path entry ready
  refine ⟨v, enteredFrame, ran, ?_, final⟩
  rw [canonicalTrace, if_pos fits]
  exact .appended (first.append invoke) (entered_pc _ _ _) (inner_link _ _ _) ran (emit.append back) (return_pc _ _ _)

theorem rejected_run {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (short : available p s < size s) :
    Completed base s (returned s (afterCapacity p s base) base) (canonicalTrace p s base) ∧
      Frame p s (returned s (afterCapacity p s base) base) := by
  obtain ⟨first, frame⟩ := prelude entry
  obtain ⟨back, final⟩ := return_path entry (rejected_ready entry frame short)
  refine ⟨?_, final⟩
  rw [canonicalTrace, if_neg (Nat.not_le_of_gt short)]
  exact .rejected (first.append back) (return_pc _ _ _)

end Discv5.Action.RISCV64
