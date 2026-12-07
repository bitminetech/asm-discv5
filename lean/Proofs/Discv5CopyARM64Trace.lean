import Proofs.Discv5CopyARM64Memory

namespace Discv5.Copy.ARM64

open Arm64

def AtSite (base : Addr) (event : Observation) : Prop :=
  ∃ site : Fin 12, event.pc = base + BitVec.ofNat 64 (4 * site.val) ∧
    event.instruction = instructions[site.val]!

theorem AtSite.instruction_mem {base : Addr} {event : Observation} (site : AtSite base event) :
    event.instruction ∈ instructions := by
  obtain ⟨i, _, expected⟩ := site
  rw [expected, getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)]
  exact List.getElem_mem (by exact i.isLt)

theorem AtSite.code_byte {base : Addr} {event : Observation} (site : AtSite base event)
    {i : Nat} (within : i < 4) : Within base 48 (event.pc + BitVec.ofNat 64 i) := by
  obtain ⟨k, pc, _⟩ := site
  refine ⟨4 * k.val + i, by have := k.isLt; omega, ?_⟩
  rw [pc, BitVec.ofNat_add, BitVec.add_assoc]

def Fits (p : Addr) (n : Nat) (access : Option (Addr × Nat)) : Prop :=
  ∀ a w, access = some (a, w) → ∀ j < w, Within p n (a + BitVec.ofNat 64 j)

private theorem none_fits (p : Addr) (n : Nat) : Fits p n none :=
  fun _ _ h => by contradiction

private theorem fits_here (p : Addr) {w n : Nat} (fit : w ≤ n) : Fits p n (some (p, w)) := by
  intro a width h j within
  cases h
  exact ⟨j, by omega, rfl⟩

private theorem fits_suffix {p : Addr} {k n : Nat} {a : Option (Addr × Nat)}
    (sub : Fits (p + BitVec.ofNat 64 k) n a) : Fits p (k + n) a :=
  fun ptr width known i bound => Discv5.Zero.ARM64.Within.suffix (sub ptr width known i bound)

theorem wordFacts {base dst src : Addr} {n : Nat} {event : Observation}
    (seen : event ∈ wordTrace base dst src n) :
    AtSite base event ∧ Fits src (8 * n) event.read ∧ Fits dst (8 * n) event.write := by
  induction n generalizing dst src with
  | zero =>
    simp only [wordTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact ⟨⟨0, by simp, rfl⟩, none_fits _ _, none_fits _ _⟩
    · exact ⟨⟨1, rfl, rfl⟩, none_fits _ _, none_fits _ _⟩
  | succ n ih =>
    rw [wordTrace, List.mem_append] at seen
    rcases seen with round | tail
    · simp only [wordSites, List.mem_cons, List.not_mem_nil, or_false] at round
      rcases round with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by simp, rfl⟩, none_fits _ _, none_fits _ _⟩
      · exact ⟨⟨1, rfl, rfl⟩, none_fits _ _, none_fits _ _⟩
      · exact ⟨⟨2, rfl, rfl⟩, fits_here _ (by omega), none_fits _ _⟩
      · exact ⟨⟨3, rfl, rfl⟩, none_fits _ _, fits_here _ (by omega)⟩
      · exact ⟨⟨4, rfl, rfl⟩, none_fits _ _, none_fits _ _⟩
      · exact ⟨⟨5, rfl, rfl⟩, none_fits _ _, none_fits _ _⟩
    · obtain ⟨site, reads, writes⟩ := ih tail
      rw [show 8 * (n + 1) = 8 + 8 * n by omega]
      exact ⟨site, fits_suffix (k := 8) reads, fits_suffix (k := 8) writes⟩

theorem byteFacts {base dst src : Addr} {n : Nat} {event : Observation}
    (seen : event ∈ byteTrace base dst src n) :
    AtSite base event ∧ Fits src n event.read ∧ Fits dst n event.write := by
  induction n generalizing dst src with
  | zero =>
    simp only [byteTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact ⟨⟨6, rfl, rfl⟩, none_fits _ _, none_fits _ _⟩
    · exact ⟨⟨11, rfl, rfl⟩, none_fits _ _, none_fits _ _⟩
  | succ n ih =>
    rw [byteTrace, List.mem_append] at seen
    rcases seen with round | tail
    · simp only [byteSites, List.mem_cons, List.not_mem_nil, or_false] at round
      rcases round with rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨6, rfl, rfl⟩, none_fits _ _, none_fits _ _⟩
      · exact ⟨⟨7, rfl, rfl⟩, fits_here _ (by omega), none_fits _ _⟩
      · exact ⟨⟨8, rfl, rfl⟩, none_fits _ _, fits_here _ (by omega)⟩
      · exact ⟨⟨9, rfl, rfl⟩, none_fits _ _, none_fits _ _⟩
      · exact ⟨⟨10, rfl, rfl⟩, none_fits _ _, none_fits _ _⟩
    · obtain ⟨site, reads, writes⟩ := ih tail
      rw [Nat.add_comm n 1]
      exact ⟨site, fits_suffix (k := 1) reads, fits_suffix (k := 1) writes⟩

theorem callFacts {base dst src : Addr} {n : Nat} {event : Observation}
    (seen : event ∈ callTrace base dst src n) :
    AtSite base event ∧ Fits src n event.read ∧ Fits dst n event.write := by
  rw [callTrace, List.mem_append] at seen
  rcases seen with word | byte
  · obtain ⟨site, reads, writes⟩ := wordFacts word
    exact ⟨site, fun a w h j i => (reads a w h j i).prefix (by omega),
      fun a w h j i => (writes a w h j i).prefix (by omega)⟩
  · obtain ⟨site, reads, writes⟩ := byteFacts byte
    have split : 8 * (n / 8) + n % 8 = n := by omega
    exact ⟨site, split ▸ fits_suffix reads, split ▸ fits_suffix writes⟩

end Discv5.Copy.ARM64
