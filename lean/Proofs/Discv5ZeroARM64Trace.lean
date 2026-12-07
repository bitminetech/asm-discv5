import Proofs.Discv5ZeroARM64Memory

namespace Discv5.Zero.ARM64

open Arm64

def AtSite (base : Addr) (event : Observation) : Prop :=
  ∃ site : Fin 10, event.pc = base + BitVec.ofNat 64 (4 * site.val) ∧
    event.instruction = instructions[site.val]!

def WriteFits (p : Addr) (n : Nat) (event : Observation) : Prop :=
  ∀ a w, event.write = some (a, w) → ∀ j < w, Within p n (a + BitVec.ofNat 64 j)

private theorem writesNone {p : Addr} {n : Nat} {event : Observation} (noWrite : event.write = none) :
    WriteFits p n event := by
  intro a w h
  rw [noWrite] at h
  contradiction

private theorem writeHere {p : Addr} {n w : Nat} {event : Observation}
    (write : event.write = some (p, w)) (fit : w ≤ n) : WriteFits p n event := by
  intro a width h j within
  rw [write] at h
  cases h
  exact ⟨j, by omega, rfl⟩

theorem wordFacts {base p : Addr} {n : Nat} {event : Observation}
    (seen : event ∈ wordTrace base p n) : AtSite base event ∧ WriteFits p (8 * n) event := by
  induction n generalizing p with
  | zero =>
    simp only [wordTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact ⟨⟨0, by simp, rfl⟩, writesNone rfl⟩
    · exact ⟨⟨1, rfl, rfl⟩, writesNone rfl⟩
  | succ n ih =>
    rw [wordTrace, List.mem_append] at seen
    rcases seen with round | tail
    · simp only [wordSites, List.mem_cons, List.not_mem_nil, or_false] at round
      rcases round with rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by simp, rfl⟩, writesNone rfl⟩
      · exact ⟨⟨1, rfl, rfl⟩, writesNone rfl⟩
      · exact ⟨⟨2, rfl, rfl⟩, writeHere rfl (by omega)⟩
      · exact ⟨⟨3, rfl, rfl⟩, writesNone rfl⟩
      · exact ⟨⟨4, rfl, rfl⟩, writesNone rfl⟩
    · obtain ⟨site, fits⟩ := ih tail
      refine ⟨site, fun a w h j inside => ?_⟩
      rw [show 8 * (n + 1) = 8 + 8 * n by omega]
      exact Within.suffix (m := 8) (fits a w h j inside)

theorem byteFacts {base p : Addr} {n : Nat} {event : Observation}
    (seen : event ∈ byteTrace base p n) : AtSite base event ∧ WriteFits p n event := by
  induction n generalizing p with
  | zero =>
    simp only [byteTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact ⟨⟨5, rfl, rfl⟩, writesNone rfl⟩
    · exact ⟨⟨9, rfl, rfl⟩, writesNone rfl⟩
  | succ n ih =>
    rw [byteTrace, List.mem_append] at seen
    rcases seen with round | tail
    · simp only [byteSites, List.mem_cons, List.not_mem_nil, or_false] at round
      rcases round with rfl | rfl | rfl | rfl
      · exact ⟨⟨5, rfl, rfl⟩, writesNone rfl⟩
      · exact ⟨⟨6, rfl, rfl⟩, writeHere rfl (by omega)⟩
      · exact ⟨⟨7, rfl, rfl⟩, writesNone rfl⟩
      · exact ⟨⟨8, rfl, rfl⟩, writesNone rfl⟩
    · obtain ⟨site, fits⟩ := ih tail
      refine ⟨site, fun a w h j inside => ?_⟩
      rw [Nat.add_comm n 1]
      exact Within.suffix (m := 1) (fits a w h j inside)

theorem callFacts {base p : Addr} {n : Nat} {event : Observation}
    (seen : event ∈ callTrace base p n) : AtSite base event ∧ WriteFits p n event := by
  rw [callTrace, List.mem_append] at seen
  rcases seen with word | byte
  · obtain ⟨site, fits⟩ := wordFacts word
    exact ⟨site, fun a w h j i => (fits a w h j i).prefix (by omega)⟩
  · obtain ⟨site, fits⟩ := byteFacts byte
    refine ⟨site, fun a w h j i => ?_⟩
    have split : 8 * (n / 8) + n % 8 = n := by omega
    exact split ▸ Within.suffix (m := 8 * (n / 8)) (fits a w h j i)

theorem AtSite.instruction_mem {base : Addr} {event : Observation} (site : AtSite base event) :
    event.instruction ∈ instructions := by
  obtain ⟨i, _, expected⟩ := site
  rw [expected, getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)]
  exact List.getElem_mem (by exact i.isLt)

theorem AtSite.code_byte {base : Addr} {event : Observation} (site : AtSite base event)
    {i : Nat} (within : i < 4) : Within base 40 (event.pc + BitVec.ofNat 64 i) := by
  obtain ⟨k, pc, _⟩ := site
  refine ⟨4 * k.val + i, by have := k.isLt; omega, ?_⟩
  rw [pc, BitVec.ofNat_add, BitVec.add_assoc]

theorem allPerm_byte {m : Memory} {p : Addr} {test : Option Perm → Bool} {n i : Nat}
    (allowed : m.allPerm test p n = true) (within : i < n) :
    m.allPerm test (p + BitVec.ofNat 64 i) 1 = true := by
  have split : n = i + (1 + (n - i - 1)) := by omega
  rw [split, allPerm_split (p := i)] at allowed
  have suffix := (Bool.and_eq_true_iff.mp allowed).2
  rw [allPerm_split (p := 1)] at suffix
  exact (Bool.and_eq_true_iff.mp suffix).1

end Discv5.Zero.ARM64
