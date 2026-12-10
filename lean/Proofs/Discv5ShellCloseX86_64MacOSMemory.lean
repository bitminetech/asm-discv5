import Proofs.Discv5ShellCloseX86_64MacOSReplay
import Proofs.Discv5BucketX86_64Saved

namespace Discv5.ShellClose.X86_64.MacOS
open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.Bucket.X86_64 (spillAddress spillRegister spills writeN_outside read_word_unchanged read_write_word)
open Discv5.ENREndpoint.X86_64 (region_offset)

def Writes (r : List Region) (previous next : Mem) : Prop :=
  ∀ a, (∀ whereAt ∈ r, ¬ whereAt.Contains a) → next.read a = previous.read a

theorem Writes.refl (r : List Region) (s : Mem) : Writes r s s := fun _ _ => rfl

theorem Writes.trans {r : List Region} {s u v : Mem} (first : Writes r s u) (next : Writes r u v) :
    Writes r s v := fun a away => (next a away).trans (first a away)

theorem wordWrites {r : List Region} (s : Mem) (a value : Val)
    (within : ∀ k < 8, ∃ target ∈ r, target.Contains (a + BitVec.ofNat 64 k)) :
    Writes r s (s.writeSize .q a value) := by
  intro p outside
  apply writeN_outside
  intro i fit same
  obtain ⟨region, member, point⟩ := within i fit
  exact outside region member (same ▸ point)

def layout (s : Cpu) : List Region := code s.rip ++ allowedRead s

theorem layout_disjoint {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (i j : Nat) (hi : i < (layout s).length)
    (hj : j < (layout s).length) (earlier : i < j) :
    (layout s)[i].Disjoint (layout s)[j] :=
  List.pairwise_iff_getElem.mp entry.distinct i j hi hj earlier

theorem frameAwayCode {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (r : Region) (h : r ∈ code s.rip) :
    r.Disjoint (frame s) := by
  have pair := List.pairwise_append.mp entry.distinct
  exact pair.2.2 _ h _ (by simp [allowedRead])

theorem frameAwayRead {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) :
    (context s).Disjoint (frame s) ∧ (frame s).Disjoint (returnSlot s) ∧
    (frame s).Disjoint ⟨lazySlot s.rip,8⟩ ∧ (frame s).Disjoint ⟨binderSlot s.rip,8⟩ := by
  exact ⟨layout_disjoint entry 4 5 (by change _ < 9; omega) (by change _ < 9; omega) (by decide),
    layout_disjoint entry 5 6 (by change _ < 9; omega) (by change _ < 9; omega) (by decide),
    layout_disjoint entry 5 7 (by change _ < 9; omega) (by change _ < 9; omega) (by decide),
    layout_disjoint entry 5 8 (by change _ < 9; omega) (by change _ < 9; omega) (by decide)⟩

theorem stable_all {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} {m : Mem} (entry : Entry g loader owned table s) (writes : Writes (allowedWrite s) s.mem m) :
    Stable s m := by
  intro r region a code
  apply writes
  intro w chosen hit
  have pair := List.pairwise_append.mp entry.distinct
  simp only [allowedWrite, List.mem_cons, List.not_mem_nil, or_false] at chosen
  rcases chosen with rfl | rfl | rfl
  · apply pair.2.2 _ region (context s) (by simp [allowedRead]) a code
    exact ⟨hit.1, by have less := hit.2; change a.toNat < s.regs.rdi.toNat + 8 at less; change a.toNat < s.regs.rdi.toNat + 64; omega⟩
  · exact frameAwayCode entry r region a code hit
  · exact pair.2.2 _ region _ (by simp [allowedRead, loaderData]) a code hit

theorem slotNat {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (n : Nat) (fit : n ≤ 10) :
    (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
  have enough := entry.stackRoom
  have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]

theorem slotInside {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) {n j : Nat}
    (positive : 0 < n) (fit : n ≤ 10) (byte : j < 8) :
    (frame s).Contains (spillAddress s n + BitVec.ofNat 64 j) := by
  have high := s.regs.rsp.isLt
  have low := entry.stackRoom
  have base := slotNat entry 10 (by decide)
  change (frame s).base.toNat ≤ _ ∧ _ < (frame s).base.toNat + 80
  rw [show (frame s).base.toNat = s.regs.rsp.toNat - 8*10 from base, BitVec.toNat_add, slotNat entry n fit,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem stackWrites {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (m : Mem) (n : Nat) (value : Val)
    (positive : 0 < n) (fit : n ≤ 10) :
    Writes (allowedWrite s) m (m.writeSize .q (spillAddress s n) value) :=
  wordWrites m _ value (fun _ used => ⟨frame s, by simp [allowedWrite], slotInside entry positive fit used⟩)

theorem spillsWrites {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (n : Nat) (fit : n ≤ 6) :
    Writes (allowedWrite s) s.mem (spills s n) := by
  induction n with
  | zero => exact .refl _ _
  | succ n ih =>
    exact (ih (by omega)).trans (stackWrites entry _ (n+1) _ (by omega) (by omega))

theorem stackReadKeeps {s : Cpu} {m : Mem}
    (keeps : ∀ a, ¬ (frame s).Contains a → m.read a = s.mem.read a)
    (r : Region) (valid : r.Valid) (apart : r.Disjoint (frame s)) (width : r.size = 8) :
    m.readSize .q r.base = s.mem.readSize .q r.base := by
  apply read_word_unchanged
  intro i fit
  apply keeps
  exact apart _ (region_offset _ valid _ (by omega))

theorem spillOut {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (n : Nat) (fit : n ≤ 6) :
    ∀ a, ¬ (frame s).Contains a → (spills s n).read a = s.mem.read a := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro a no
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega) _ no]
    intro j hj same
    exact no (same ▸ slotInside entry (by omega : 0 < n+1) (by omega : n+1 ≤ 10) hj)

theorem layout_read_word {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} {m : Mem} (entry : Entry g loader owned table s)
    (writes : Writes (allowedWrite s) s.mem m) (i : Nat) (index : i = 6 ∨ i = 8) :
    let r := (layout s)[i]'(by change _ < 9; rcases index with rfl | rfl <;> decide)
    m.readSize .q r.base = s.mem.readSize .q r.base := by
  have hi : i < (layout s).length := by change _ < 9; rcases index with rfl | rfl <;> decide
  let r := (layout s)[i]
  have size : r.size = 8 := by rcases index with rfl | rfl <;> rfl
  have valid : r.Valid := entry.stable _ (List.getElem_mem hi)
  apply read_word_unchanged
  intro k fit
  have inside : r.Contains (r.base + BitVec.ofNat 64 k) :=
    region_offset _ valid _ (by omega)
  apply writes
  intro w chosen hit
  simp only [allowedWrite, List.mem_cons, List.not_mem_nil, or_false] at chosen
  rcases chosen with rfl | rfl | rfl
  · have h := layout_disjoint entry 4 i (by change _ < 9; decide) hi (by rcases index with rfl | rfl <;> decide)
    apply h _ _ inside
    have less : (r.base + BitVec.ofNat 64 k).toNat < s.regs.rdi.toNat + 8 := hit.2
    exact ⟨hit.1, show (r.base + BitVec.ofNat 64 k).toNat < s.regs.rdi.toNat + 64 by omega⟩
  · exact layout_disjoint entry 5 i (by change _ < 9; decide) hi (by rcases index with rfl | rfl <;> decide) _ hit inside
  · rcases index with rfl | rfl
    · exact layout_disjoint entry 6 7 (by change _ < 9; decide) (by change _ < 9; decide) (by decide) _ inside hit
    · exact layout_disjoint entry 7 8 (by change _ < 9; decide) (by change _ < 9; decide) (by decide) _ hit inside

theorem wordApart {m : Mem} {a b value : Val} (unshared : ∀ i < 8, ∀ j < 8,
    a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    (m.writeSize .q b value).readSize .q a = m.readSize .q a := by
  apply read_word_unchanged
  intro i fit
  exact writeN_outside _ _ _ _ 8 (fun j hj same => unshared i fit j hj same)

theorem stackWordApart {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s)
    {n m i j : Nat} (nPos : 0 < n) (mPos : 0 < m) (nFit : n ≤ 10) (mFit : m ≤ 10)
    (distinct : n ≠ m) (iFit : i < 8) (jFit : j < 8) :
    spillAddress s n + BitVec.ofNat 64 i ≠ spillAddress s m + BitVec.ofNat 64 j := by
  intro eq
  have same := congrArg BitVec.toNat eq
  have high := s.regs.rsp.isLt
  have enough := entry.stackRoom
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at same
  rw [slotNat entry n nFit, slotNat entry m mFit,
    Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at same
  omega

end Discv5.ShellClose.X86_64.MacOS
