import Proofs.Discv5ActionRISCV64Run

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside pushState push_mem)

set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

private theorem count_valid {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) : (Region.mk (countField p s) 8).Valid := by
  have valid := buffer_valid entry
  have fit := header_fits entry
  change (buffer p s).toNat + capacity p s ≤ 2^64 at valid
  change 24 + used p s ≤ capacity p s at fit
  change (buffer p s + 16#64).toNat + 8 ≤ 2^64
  rw [BitVec.toNat_add]
  change ((buffer p s).toNat + 16) % 2^64 + 8 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem offset_in {r : Region} (valid : r.Valid) {j : Nat} (i : j < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 j) := by
  have span := region_span valid (off := j) (n := 1) (by omega)
  simpa using span 0 (by decide)

private theorem add_offset (p : Address) (i j : Nat) :
    p + BitVec.ofNat 64 i + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem same_offset {p : Address} {i j : Nat} (first : i < 2^64) (second : j < 2^64)
    (same : p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 j) : i = j := by
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp same)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt first, Nat.mod_eq_of_lt second] using eq

private theorem count_output_separate {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (space : size s ≤ available p s) {i j : Nat} (inCount : i < 8) (inOutput : j < size s) :
    p.physical (countField p s + BitVec.ofNat 64 i) ≠ p.physical (output p s + BitVec.ofNat 64 j) := by
  intro alias
  have identity := entry.platform.writeDistinct _ _ (.inr (count_span entry i inCount))
    (.inr (output_span entry space j inOutput)) alias
  have fit := allocation_fits entry space
  have limit : capacity p s < 2^64 := (readWord p s (buffer p s)).isLt
  change buffer p s + BitVec.ofNat 64 16 + BitVec.ofNat 64 i =
    buffer p s + BitVec.ofNat 64 (bufferHeader + used p s) + BitVec.ofNat 64 j at identity
  rw [add_offset, add_offset] at identity
  have offsets := same_offset (by omega) (by omega) identity
  unfold bufferHeader at offsets
  omega

theorem store_outside {p : Placement} {extent : Nat} {s u : Machine} {base a value physical : Address}
    (entry : Entry p extent s base) (site : SiteIndex) (owns : Span (bufferLoan p s) a 8)
    (aligned : a.toNat % 8 = 0) (away : ∀ i < 8, physical ≠ p.physical (a + BitVec.ofNat 64 i)) :
    (afterStore p base site u a value).mem[physical.toNat]? = u.mem[physical.toNat]? := by
  apply patch_word_outside
  intro i hi
  rw [← entry.platform.contiguous a (fun j hj => .inr (owns j hj)) aligned i hi]
  exact away i hi

theorem store_byte {p : Placement} {extent : Nat} {s u : Machine} {base a value : Address}
    (entry : Entry p extent s base) (site : SiteIndex) (owns : Span (bufferLoan p s) a 8)
    (aligned : a.toNat % 8 = 0) {i : Nat} (fit : i < 8) :
    (afterStore p base site u a value).mem[(p.physical (a + BitVec.ofNat 64 i)).toNat]? = some (littleByte value i) := by
  have mapping := entry.platform.contiguous a (fun j hj => .inr (owns j hj)) aligned i fit
  change (patchWord (advance base site u) (p.physical a) value).mem[(p.physical (a + BitVec.ofNat 64 i)).toNat]? = _
  rw [mapping, patch_word_byte _ _ _ _ fit]
  congr 1

theorem native_count_word {p : Placement} {extent : Nat} {s u : Machine} {base a value : Address}
    (entry : Entry p extent s base) (site : SiteIndex) (owns : Span (bufferLoan p s) a 8)
    (aligned : a.toNat % 8 = 0) : readWord p (afterStore p base site u a value) a = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit fit
  have within : bit / 8 < 8 := by omega
  have low : bit % 8 < 8 := by omega
  have relation : 8 * (bit / 8) + bit % 8 = bit := by omega
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p (afterStore p base site u a value)) a (bit / 8) within)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [low, decide_true, Bool.true_and, relation] at octet
  unfold readWord
  rw [octet]
  change (((afterStore p base site u a value).mem[(p.physical (a + BitVec.ofNat 64 (bit/8))).toNat]?).getD (0#8)).getLsbD
    (bit % 8) = _
  rw [store_byte entry site owns aligned within]
  simp [littleByte, low, relation]

theorem zero_outside {p : Placement} {extent : Nat} {s v : Machine} {base a : Address}
    (callee : Equal Discv5.Zero.RISCV64.requirements) (entry : Entry p extent s base)
    (before : Frame p s (entered p s base)) (space : size s ≤ available p s)
    (run : Discv5.Zero.RISCV64.Completed (target base) (entered p s base) v (childTrace p s base))
    (away : ∀ i < size s, a ≠ p.physical (output p s + BitVec.ofNat 64 i)) :
    v.mem[a.toNat]? = (entered p s base).mem[a.toNat]? := by
  have proof := (callee.memorySafety (zeroPlacement p) p.ordinary _ _ _ _
    (zero_entry entry before space) run).2.2
  apply proof
  rintro ⟨i, fit, eq⟩
  have ptr : Discv5.StoreBE.RISCV64.pointer (entered p s base) = output p s := by
    simp only [Discv5.StoreBE.RISCV64.pointer, (entered_args p s base).1, Option.getD_some]
  rw [ptr] at eq
  rw [child_output] at fit
  exact away i fit (BitVec.eq_of_toNat_eq eq)

theorem after_zero_count {p : Placement} {extent : Nat} {s v : Machine} {base : Address}
    (callee : Equal Discv5.Zero.RISCV64.requirements) (entry : Entry p extent s base)
    (before : Frame p s (entered p s base)) (space : size s ≤ available p s)
    (run : Discv5.Zero.RISCV64.Completed (target base) (entered p s base) v (childTrace p s base)) :
    readWord p (emitted p s base v) (countField p s) = newCount p s := by
  have low : Span (bufferLoan p s) (output p s) 8 := by simpa using output_slice entry space 0 (by decide)
  have high : Span (bufferLoan p s) (output p s + 8#64) 8 := output_slice entry space 8 (by decide)
  have minSize := entry.requestHeader
  change 16 ≤ size s at minSize
  have stable : readWord p (emitted p s base v) (countField p s) = readWord p (entered p s base) (countField p s) := by
    apply word_agrees
    intro i hi
    have between (j : Nat) (fit : j < size s) := count_output_separate entry space hi fit
    have first := store_outside (u := v) entry 31 low (output_align entry space) (value := argSize s)
      (fun j hj => between j (by omega))
    have second := store_outside (u := writtenSize p s base v) entry 32 high (kind_aligned entry space)
      (value := argKind s) (fun j hj => by
        change _ ≠ p.physical (output p s + BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
        rw [add_offset]
        exact between (8+j) (by omega))
    exact second.trans (first.trans (zero_outside callee entry before space run between))
  rw [stable]
  have count := native_count_word (u := readyCount p s base) (value := newCount p s) entry 27
    (count_span entry) (count_aligned entry)
  exact count

theorem success_keeps_other_bytes {p : Placement} {extent : Nat} {s v : Machine} {base : Address}
    (callee : Equal Discv5.Zero.RISCV64.requirements) (entry : Entry p extent s base)
    (before : Frame p s (entered p s base)) (space : size s ≤ available p s)
    (run : Discv5.Zero.RISCV64.Completed (target base) (entered p s base) v (childTrace p s base))
    {a : Address} (notStack : ¬ OwnStack p s a) (notOutput : ¬ Published p s a) :
    (emitted p s base v).mem[a.toNat]? = s.mem[a.toNat]? := by
  have low : Span (bufferLoan p s) (output p s) 8 := by simpa using output_slice entry space 0 (by decide)
  have high : Span (bufferLoan p s) (output p s + 8#64) 8 := output_slice entry space 8 (by decide)
  have minSize := entry.requestHeader
  change 16 ≤ size s at minSize
  have offOutput (i : Nat) (hi : i < size s) : a ≠ p.physical (output p s + BitVec.ofNat 64 i) := by
    intro eq
    exact notOutput ⟨_, .inr (offset_in (output_valid entry space) hi), eq.symm⟩
  have offCount (i : Nat) (hi : i < 8) : a ≠ p.physical (countField p s + BitVec.ofNat 64 i) := by
    intro eq
    exact notOutput ⟨_, .inl (offset_in (count_valid entry) hi), eq.symm⟩
  have first := store_outside (u := v) entry 31 low (output_align entry space) (value := argSize s)
    (fun j hj => offOutput j (by omega))
  have second := store_outside (u := writtenSize p s base v) entry 32 high (kind_aligned entry space)
    (value := argKind s) (fun j hj => by
      change _ ≠ p.physical (output p s + BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
      rw [add_offset]
      exact offOutput (8+j) (by omega))
  have count := store_outside (u := readyCount p s base) entry 27
    (count_span entry) (count_aligned entry) (value := newCount p s) offCount
  have stackBytes := spill_outside entry 13 (by decide) (fun addr onStack eq => notStack ⟨addr, onStack, eq⟩)
  have original : (readyCount p s base).mem = (pushState p s base 13).mem := rfl
  have countPreserved : (entered p s base).mem[a.toNat]? = (readyCount p s base).mem[a.toNat]? := count
  have stackPreserved : (readyCount p s base).mem[a.toNat]? = s.mem[a.toNat]? := by
    rw [original, push_mem]
    exact stackBytes
  exact second.trans (first.trans ((zero_outside callee entry before space run offOutput).trans
    (countPreserved.trans stackPreserved)))

theorem published_bytes {p : Placement} {extent : Nat} {s v : Machine} {base : Address}
    (callee : Equal Discv5.Zero.RISCV64.requirements) (entry : Entry p extent s base)
    (before : Frame p s (entered p s base)) (space : size s ≤ available p s)
    (run : Discv5.Zero.RISCV64.Completed (target base) (entered p s base) v (childTrace p s base))
    (i : Nat) (inside : i < size s) :
    (view p (emitted p s base v)).byteAt (output p s + BitVec.ofNat 64 i) =
      (⟨bufferHeader + used p s, size s, used p s + size s, argKind s⟩ : Reservation).byte i := by
  let a := output p s + BitVec.ofNat 64 i
  have iBound : size s < 2^64 := (argSize s).isLt
  have minSize := entry.requestHeader
  change 16 ≤ size s at minSize
  have low : Span (bufferLoan p s) (output p s) 8 := by simpa using output_slice entry space 0 (by decide)
  have high : Span (bufferLoan p s) (output p s + 8#64) 8 := output_slice entry space 8 (by decide)
  have different (j : Nat) (hj : j < size s) (neq : i ≠ j) : p.physical a ≠ p.physical (output p s + BitVec.ofNat 64 j) := by
    intro same
    have address := entry.platform.writeDistinct _ _ (.inr (output_span entry space i inside))
      (.inr (output_span entry space j hj)) same
    exact neq (same_offset (by omega) (by omega) address)
  have protectKind (above : i < 8 ∨ 16 ≤ i) (j : Nat) (hj : j < 8) :
      p.physical a ≠ p.physical (output p s + 8#64 + BitVec.ofNat 64 j) := by
    change _ ≠ p.physical (output p s + BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
    rw [add_offset]
    exact different (8+j) (by omega) (by omega)
  change ((writtenKind p s base v).mem[(p.physical a).toNat]?.getD (0#8)) = _
  unfold Reservation.byte
  by_cases small : i < 8
  · rw [if_pos small]
    have keep := store_outside (u := writtenSize p s base v) entry 32 high (kind_aligned entry space)
      (value := argKind s) (protectKind (.inl small))
    have fresh := store_byte (u := v) (value := argSize s) entry 31 low (output_align entry space) small
    rw [writtenKind, keep, writtenSize, fresh, Option.getD_some]
    rw [size, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [if_neg small]
    by_cases mid : i < actionHeader
    · rw [if_pos mid]
      have address : a = output p s + 8#64 + BitVec.ofNat 64 (i-8) := by
        change a = output p s + BitVec.ofNat 64 8 + BitVec.ofNat 64 (i-8)
        rw [add_offset, show 8 + (i-8) = i by omega]
      have fresh := store_byte (u := writtenSize p s base v) (value := argKind s) entry 32 high
        (kind_aligned entry space) (i := i-8) (by unfold actionHeader at mid; omega)
      rw [address, writtenKind, fresh, Option.getD_some]
    · rw [if_neg mid]
      have large : 16 ≤ i := Nat.le_of_not_gt mid
      have keepHi := store_outside (u := writtenSize p s base v) entry 32 high (kind_aligned entry space)
        (value := argKind s) (protectKind (.inr large))
      have keepLo := store_outside (u := v) entry 31 low (output_align entry space) (value := argSize s)
        (fun j hj => different j (by omega) (by omega))
      rw [writtenKind, keepHi, writtenSize, keepLo]
      have result := (callee.reference (zeroPlacement p) p.ordinary (target base)
        (entered p s base) v _ (zero_entry entry before space) run).2
      have address : (Discv5.Zero.RISCV64.output (entered p s base)).Contains a := by
        rw [child_output]
        exact offset_in (output_valid entry space) inside
      have fresh := result a address
      have selected : (Discv5.Zero.RISCV64.output (entered p s base)).Contains a := address
      change (Discv5.StoreBE.RISCV64.pointer (entered p s base)).toNat ≤ a.toNat ∧
        a.toNat < (Discv5.StoreBE.RISCV64.pointer (entered p s base)).toNat +
          (Discv5.Zero.RISCV64.count (entered p s base)).toNat at selected
      rw [Discv5.Zero.reference, if_pos selected] at fresh
      exact fresh

theorem reference_success {p : Placement} {extent : Nat} {s v : Machine} {base : Address}
    (callee : Equal Discv5.Zero.RISCV64.requirements) (entry : Entry p extent s base)
    (before : Frame p s (entered p s base)) (space : size s ≤ available p s)
    (run : Discv5.Zero.RISCV64.Completed (target base) (entered p s base) v (childTrace p s base)) :
    Result p s (returned s (emitted p s base v) base) := by
  unfold Result
  rw [reference_fits space]
  refine ⟨(return_result _ _ _).trans (emitted_result _ _ _ _), ?_, ?_, ?_⟩
  · rw [readWord_congr p _ (return_memory _ _ _)]
    exact after_zero_count callee entry before space run
  · intro i hi
    unfold view
    rw [return_memory]
    exact published_bytes callee entry before space run i hi
  · intro a stk out
    rw [return_memory]
    exact success_keeps_other_bytes callee entry before space run stk out

theorem reference_rejected {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (short : available p s < size s) :
    Result p s (returned s (afterCapacity p s base) base) := by
  unfold Result
  rw [reference_short short]
  refine ⟨(return_result _ _ _).trans (rejected_result _ _ _), ?_⟩
  intro a outside
  have same : (afterCapacity p s base).mem = (pushState p s base 13).mem := rfl
  rw [return_memory, same, push_mem]
  exact spill_outside entry 13 (by decide) (fun addr contains eq => outside ⟨addr, contains, eq⟩)

end Discv5.Action.RISCV64
