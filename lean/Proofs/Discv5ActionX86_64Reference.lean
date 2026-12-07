import Proofs.Discv5ActionX86_64Run

namespace Discv5.Action.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spills read_word_unchanged read_write_word read_written_byte offset_in)

set_option maxRecDepth 9500
set_option maxHeartbeats 1000000

private theorem count_valid {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    (Region.mk (countField s) 8).Valid := by
  have loan := buffer_valid entry
  have fits := header_fit entry
  change (buffer s).toNat + capacity s ≤ 2^64 at loan
  change 24 + used s ≤ capacity s at fits
  change (buffer s + 16#64).toNat + 8 ≤ 2^64
  rw [BitVec.toNat_add]
  change ((buffer s).toNat + 16) % 2^64 + 8 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem relative_offset {p : Address} {i j : Nat} (fitI : i < 2^64) (fitJ : j < 2^64)
    (equal : p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 j) : i = j := by
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp equal)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fitI, Nat.mod_eq_of_lt fitJ] using h

private theorem add_offset (p : Address) (i j : Nat) :
    p + BitVec.ofNat 64 i + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem count_separate {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (space : size s ≤ available s) {i j : Nat} (inCount : i < 8) (inOutput : j < size s) :
    countField s + BitVec.ofNat 64 i ≠ output s + BitVec.ofNat 64 j := by
  intro equal
  have fit := output_fit entry space
  have limit : capacity s < 2^64 := (s.mem.readSize .q (buffer s)).isLt
  change buffer s + BitVec.ofNat 64 16 + BitVec.ofNat 64 i =
    buffer s + BitVec.ofNat 64 (bufferHeader + used s) + BitVec.ofNat 64 j at equal
  rw [add_offset, add_offset] at equal
  have offsets := relative_offset (by omega) (by omega) equal
  unfold bufferHeader at offsets
  omega

private theorem write_little (m : Mem) (a word : Address) (i : Nat) (fit : i < 8) :
    (m.writeSize .q a word).read (a + BitVec.ofNat 64 i) = littleByte word i := by
  change (m.writeN a word 8).read (a + BitVec.ofNat 64 i) = _
  rw [read_written_byte m a word 8 i fit (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [littleByte, BitVec.getLsbD_ushiftRight, hj, Nat.add_comm]

theorem kept_outside_result {g : Grants} {extent : Nat} {s : Cpu} (callee : Equal Discv5.Zero.X86_64.requirements)
    (entry : Entry g extent s) (space : size s ≤ available s) {a : Address} (frame : ¬ (stack s).Contains a)
    (out : ¬ ResultBytes s a) : (emitted s).mem.read a = s.mem.read a := by
  have canZero := (callee.memorySafety g _ _ _ (zero_entry entry space) (zero_run entry space)).2
  have noZero : ¬ (Discv5.Zero.X86_64.outputExtent (entered s)).Contains a := fun h => out (.inr h)
  have h := entry.requestHeader
  unfold actionHeader at h
  have away (i : Nat) (fit : i < size s) : a ≠ output s + BitVec.ofNat 64 i := by
    intro eq
    exact noZero (eq ▸ offset_in (output_valid entry space) fit)
  change ((((zeroedState s).mem.writeSize .q (output s) s.regs.rdx).writeSize .q (output s + 8#64) (kind s))).read a = _
  rw [word_outside, word_outside, canZero _ noZero]
  · change (((spills s 6).writeSize .q (countField s) (BitVec.ofNat 64 (used s + size s))).writeSize
      .q (spillAddress s 8) (resume s.rip)).read a = _
    rw [word_outside, word_outside, spill_outside entry 6 (by decide) frame]
    · intro i byte eq
      exact out (.inl (eq ▸ offset_in (count_valid entry) byte))
    · intro i byte eq
      exact frame (eq ▸ spill_span entry (n := 8) (by decide) (by decide) i byte)
  · exact fun i byte => away i (by omega)
  · intro i byte
    change a ≠ output s + BitVec.ofNat 64 8 + BitVec.ofNat 64 i
    rw [add_offset]
    exact away (8+i) (by omega)

theorem published_count {g : Grants} {extent : Nat} {s : Cpu} (callee : Equal Discv5.Zero.X86_64.requirements)
    (entry : Entry g extent s) (space : size s ≤ available s) :
    (emitted s).mem.readSize .q (countField s) = BitVec.ofNat 64 (used s + size s) := by
  have stable : (emitted s).mem.readSize .q (countField s) = (storedCount s).mem.readSize .q (countField s) := by
    apply read_word_unchanged
    intro i byte
    have h := entry.requestHeader
    unfold actionHeader at h
    have inLoan := count_span entry i byte
    have separation j (within : j < size s) := count_separate entry space byte within
    have noZero : ¬ (Discv5.Zero.X86_64.outputExtent (entered s)).Contains (countField s + BitVec.ofNat 64 i) := by
      intro hit
      let j := (countField s + BitVec.ofNat 64 i).toNat - (output s).toNat
      change (output s).toNat ≤ (countField s + BitVec.ofNat 64 i).toNat ∧
        (countField s + BitVec.ofNat 64 i).toNat < (output s).toNat + size s at hit
      have fits : j < size s := by unfold j; omega
      apply separation j fits
      apply BitVec.eq_of_toNat_eq
      have bound := (countField s + BitVec.ofNat 64 i).isLt
      have jBound : j < 2^64 := by unfold j; omega
      have sum : (output s).toNat + j = (countField s + BitVec.ofNat 64 i).toNat := by unfold j; omega
      symm
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt jBound, sum, Nat.mod_eq_of_lt bound]
    have frame := (callee.memorySafety g _ _ _ (zero_entry entry space) (zero_run entry space)).2
    change (((zeroedState s).mem.writeSize .q (output s) s.regs.rdx).writeSize .q (output s + 8#64) (kind s)).read _ = _
    rw [word_outside, word_outside, frame _ noZero]
    · change ((storedCount s).mem.writeSize .q (spillAddress s 8) (resume s.rip)).read _ = _
      apply word_outside
      intro j hj same
      exact (entry.stackApart _ (same ▸ spill_span entry (n := 8) (by decide) (by decide) j hj)).2.2.2.1 inLoan
    · exact fun j hj => separation j (by omega)
    · intro j hj
      change countField s + BitVec.ofNat 64 i ≠ output s + BitVec.ofNat 64 8 + BitVec.ofNat 64 j
      rw [add_offset]
      exact separation (8+j) (by omega)
  rw [stable]
  exact read_write_word _ _ _

theorem published_bytes {g : Grants} {extent : Nat} {s : Cpu} (callee : Equal Discv5.Zero.X86_64.requirements)
    (entry : Entry g extent s) (space : size s ≤ available s) (i : Nat) (within : i < size s) :
    (emitted s).mem.read (output s + BitVec.ofNat 64 i) =
      (⟨bufferHeader + used s, size s, used s + size s, kind s⟩ : Reservation).byte i := by
  have sizeBound : size s < 2^64 := s.regs.rdx.isLt
  change (((zeroedState s).mem.writeSize .q (output s) s.regs.rdx).writeSize .q (output s + 8#64) (kind s)).read _ =
    (if i < 8 then littleByte (BitVec.ofNat 64 (size s)) i else if i < actionHeader then littleByte (kind s) (i-8) else 0)
  by_cases low : i < 8
  · rw [if_pos low, word_outside, write_little _ _ _ _ low]
    · rw [size, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · intro j hj eq
      change output s + BitVec.ofNat 64 i = output s + BitVec.ofNat 64 8 + BitVec.ofNat 64 j at eq
      rw [add_offset] at eq
      have := relative_offset (by omega) (by omega) eq
      omega
  · rw [if_neg low]
    by_cases high : i < actionHeader
    · rw [if_pos high]
      change i < 16 at high
      have pos : output s + BitVec.ofNat 64 i = output s + BitVec.ofNat 64 8 + BitVec.ofNat 64 (i-8) := by
        rw [add_offset, show 8 + (i-8) = i by omega]
      rw [pos]
      exact write_little _ _ _ _ (by omega)
    · rw [if_neg high, word_outside, word_outside]
      · have data := (callee.reference g _ _ _ (zero_entry entry space) (zero_run entry space)).2
        rw [data]
        unfold Discv5.Zero.reference
        have member : (Region.mk (output s) (size s)).Contains (output s + BitVec.ofNat 64 i) := by
          exact offset_in (output_valid entry space) within
        exact if_pos member
      · intro j hj eq
        have index := relative_offset (by omega) (by omega) eq
        omega
      · intro j hj eq
        change output s + BitVec.ofNat 64 i = output s + BitVec.ofNat 64 8 + BitVec.ofNat 64 j at eq
        rw [add_offset] at eq
        have index := relative_offset (by omega) (by omega) eq
        change ¬ i < 16 at high
        omega

theorem specified_result {g : Grants} {extent : Nat} {s : Cpu} (callee : Equal Discv5.Zero.X86_64.requirements)
    (entry : Entry g extent s) : Result s (returned s (epilogueStart s)) := by
  unfold Result
  by_cases fits : size s ≤ available s
  · rw [reference_fits fits, epilogueStart, if_pos fits]
    exact ⟨rfl, published_count callee entry fits, published_bytes callee entry fits,
      fun _ stk body => kept_outside_result callee entry fits stk body⟩
  · rw [reference_short (Nat.lt_of_not_ge fits), epilogueStart, if_neg fits]
    exact ⟨rfl, fun _ outside => spill_outside entry 6 (by decide) outside⟩

end Discv5.Action.X86_64
