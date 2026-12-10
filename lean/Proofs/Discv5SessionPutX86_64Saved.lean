import Proofs.Discv5SessionPutX86_64Compose
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spillRegister spills)
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem spill_nat (s : Cpu) (lower : 64 ≤ s.regs.rsp.toNat) {n : Nat} (bound : n ≤ 8) :
    (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
  have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]

theorem spill_separate (s : Cpu) (lower : 64 ≤ s.regs.rsp.toNat) {i k : Nat}
    (one : 0 < i) (two : 0 < k) (first : i ≤ 8) (second : k ≤ 8) (distinct : i ≠ k) :
    ∀ j < 8, ∀ q < 8,
      spillAddress s i + BitVec.ofNat 64 j ≠ spillAddress s k + BitVec.ofNat 64 q := by
  intro j hj q hq equal
  have h := congrArg BitVec.toNat equal
  have natI := spill_nat s lower first
  have natK := spill_nat s lower second
  have stackFits := s.regs.rsp.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    natI, natK, Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (show q < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * i + j < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * k + q < 2^64 by omega)] at h
  omega

theorem spill_read_other (s : Cpu) (lower : 64 ≤ s.regs.rsp.toNat) (memory : Mem)
    (value : Address) {i k : Nat} (one : 0 < i) (two : 0 < k)
    (first : i ≤ 8) (second : k ≤ 8) (distinct : i ≠ k) :
    (memory.writeSize .q (spillAddress s k) value).readSize .q (spillAddress s i) =
      memory.readSize .q (spillAddress s i) := by
  apply word_read_after_store
  intro j hj q hq
  exact spill_separate s lower one two first second distinct j hj q hq

theorem original_saved_word (s : Cpu) (lower : 64 ≤ s.regs.rsp.toNat) (n : Nat) (room : n ≤ 6)
    {i : Nat} (used : i < n) :
    (spills s n).readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases newest : i = n
    · subst i
      exact Discv5.Bucket.X86_64.read_write_word _ _ _
    · rw [spill_read_other s lower _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact ih (by omega) (by omega)

theorem find_input_saved_word (s : Cpu) (lower : 64 ≤ s.regs.rsp.toNat) {i : Nat} (used : i < 6) :
    (findInput s).mem.readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  rw [find_input_memory, spill_read_other s lower _ _ (by omega) (by decide) (by omega) (by decide) (by omega)]
  exact original_saved_word s lower 6 (by decide) used


theorem tail_saved_address (s : Cpu) (i : Nat) (bound : i < 6) :
    tailSP s + BitVec.ofNat 64 (8 * (i + 1)) = spillAddress s (6 - i) := by
  have sp := (find_input_registers s).1
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [tailSP, sp, spillAddress, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> exact congrArg (s.regs.rsp + ·) (by decide)

theorem tail_return_address (s : Cpu) : tailSP s + 56#64 = s.regs.rsp := by
  have sp := (find_input_registers s).1
  simp only [tailSP, sp]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -64#64 + (8#64 + 56#64) = 0#64 by decide, BitVec.add_zero]

theorem original_return_word (s : Cpu)
    (apart : ∀ i < 8, ∀ k < 8, ∀ j < 8,
      s.regs.rsp + BitVec.ofNat 64 i ≠ spillAddress s (k + 1) + BitVec.ofNat 64 j) :
    (findInput s).mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  unfold Mem.readSize
  apply Discv5.IPLAN.X86_64.readN_eq
  intro i hi
  exact find_input_read_away s _ (apart i (by simpa using hi))


theorem tail_final_sp (s : Cpu) : tailSP s + 64#64 = s.regs.rsp + 8#64 := by
  have sp := (find_input_registers s).1
  simp only [tailSP, sp]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact congrArg (s.regs.rsp + ·) (by decide)

theorem entry_return_abi {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (policy : TerminationPolicy authority g1 g2 stop s)
    (lower : 64 ≤ s.regs.rsp.toNat)
    (returnApart : ∀ i < 8, ∀ k < 8, ∀ j < 8,
      s.regs.rsp + BitVec.ofNat 64 i ≠ spillAddress s (k + 1) + BitVec.ofNat 64 j) :
    ∃ t events, Replay s.rip stop s events t ∧ t.rip = stop ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = Discv5.SessionPut.ExpectedX86_64.selectedAddress s ∧
      t.regs.r15 = s.regs.r15 ∧ t.regs.r14 = s.regs.r14 ∧
      t.regs.r13 = s.regs.r13 ∧ t.regs.r12 = s.regs.r12 ∧
      t.regs.rbp = s.regs.rbp ∧ t.regs.rbx = s.regs.rbx ∧ t.ms = none ∧
      s.mem.readSize .q s.regs.rsp = stop := by
  obtain ⟨t, events, run, pc, sp, rax, r15, r14, r13, r12, rbp, rbx, live⟩ := entry_to_return policy
  have w15 := find_input_saved_word s lower (i := 5) (by decide)
  have w14 := find_input_saved_word s lower (i := 4) (by decide)
  have w13 := find_input_saved_word s lower (i := 3) (by decide)
  have w12 := find_input_saved_word s lower (i := 2) (by decide)
  have wbp := find_input_saved_word s lower (i := 1) (by decide)
  have wbx := find_input_saved_word s lower (i := 0) (by decide)
  have ret : s.mem.readSize .q s.regs.rsp = stop := by
    rw [← original_return_word s returnApart, ← tail_return_address s]
    exact policy.returnStop
  refine ⟨t, events, run, pc, ?_, rax, ?_, ?_, ?_, ?_, ?_, ?_, live, ret⟩
  · simpa [tail_final_sp] using sp
  · have addr := tail_saved_address s 0 (by decide)
    change tailSP s + 8#64 = spillAddress s 6 at addr
    rw [addr] at r15
    simpa [spillRegister, Regs.get] using r15.trans w15
  · have addr := tail_saved_address s 1 (by decide)
    change tailSP s + 16#64 = spillAddress s 5 at addr
    rw [addr] at r14
    simpa [spillRegister, Regs.get] using r14.trans w14
  · have addr := tail_saved_address s 2 (by decide)
    change tailSP s + 24#64 = spillAddress s 4 at addr
    rw [addr] at r13
    simpa [spillRegister, Regs.get] using r13.trans w13
  · have addr := tail_saved_address s 3 (by decide)
    change tailSP s + 32#64 = spillAddress s 3 at addr
    rw [addr] at r12
    simpa [spillRegister, Regs.get] using r12.trans w12
  · have addr := tail_saved_address s 4 (by decide)
    change tailSP s + 40#64 = spillAddress s 2 at addr
    rw [addr] at rbp
    simpa [spillRegister, Regs.get] using rbp.trans wbp
  · have addr := tail_saved_address s 5 (by decide)
    change tailSP s + 48#64 = spillAddress s 1 at addr
    rw [addr] at rbx
    simpa [spillRegister, Regs.get] using rbx.trans wbx

end Discv5.SessionPut.X86_64
