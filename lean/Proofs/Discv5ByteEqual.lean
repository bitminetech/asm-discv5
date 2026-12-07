import Models.Discv5ByteEqual
import Reference.Discv5ByteEqual

namespace Discv5.Model.ByteEqual

theorem scan_difference_eq_zero_iff (memory : Nat → BitVec 8)
    (a b : Nat) (difference : BitVec 8) (count : Nat) :
    (scan memory a b difference count).difference = 0#8 ↔
      difference = 0#8 ∧ ∀ i, i < count → memory (a + i) = memory (b + i) := by
  induction count generalizing a b difference with
  | zero => simp [scan]
  | succ count ih =>
    rw [scan, ih, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
    constructor
    · rintro ⟨⟨zero, first⟩, rest⟩
      refine ⟨zero, fun i inside => ?_⟩
      cases i with
      | zero => simpa using first
      | succ i =>
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using rest i (by omega)
    · rintro ⟨zero, all⟩
      refine ⟨⟨zero, ?_⟩, fun i inside => ?_⟩
      · simpa using all 0 (by omega)
      · simpa [Nat.add_assoc, Nat.add_comm 1 i] using all (i + 1) (by omega)

theorem scan_result (memory : Nat → BitVec 8) (a b count : Nat) :
    result (scan memory a b 0 count) =
      Reference.byteEqual (fun i => memory (a + i)) (fun i => memory (b + i)) count := by
  unfold result Reference.byteEqual
  simp [scan_difference_eq_zero_iff, List.all_eq_true, List.mem_range]

theorem scan_reads (memory : Nat → BitVec 8) (a b : Nat)
    (difference : BitVec 8) (count : Nat) :
    (scan memory a b difference count).reads =
      (List.range count).map (fun i => (a + i, b + i)) := by
  induction count generalizing a b difference with
  | zero => rfl
  | succ count ih =>
    rw [scan, ih, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem scan_read_count (memory : Nat → BitVec 8) (a b : Nat)
    (difference : BitVec 8) (count : Nat) :
    (scan memory a b difference count).reads.length = count := by
  simp [scan_reads]

theorem scan_read_footprint (memory : Nat → BitVec 8) (a b : Nat)
    (difference : BitVec 8) (count : Nat) (read : Nat × Nat) :
    read ∈ (scan memory a b difference count).reads ↔
      ∃ i, i < count ∧ read = (a + i, b + i) := by
  simp [scan_reads, List.mem_map, List.mem_range, eq_comm]

theorem scan_reads_depend_only_on_addresses_and_count (left right : Nat → BitVec 8)
    (a b : Nat) (differenceLeft differenceRight : BitVec 8) (count : Nat) :
    (scan left a b differenceLeft count).reads = (scan right a b differenceRight count).reads := by
  simp [scan_reads]

theorem scan_reads_fit_u64 (memory : Nat → BitVec 8) (a b count : Nat)
    (difference : BitVec 8) (aEnd : a + count ≤ 2 ^ 64)
    (bEnd : b + count ≤ 2 ^ 64) (read : Nat × Nat)
    (observed : read ∈ (scan memory a b difference count).reads) :
    read.1 < 2 ^ 64 ∧ read.2 < 2 ^ 64 := by
  obtain ⟨i, inside, rfl⟩ := (scan_read_footprint memory a b difference count read).mp observed
  constructor <;> dsimp <;> omega

end Discv5.Model.ByteEqual
