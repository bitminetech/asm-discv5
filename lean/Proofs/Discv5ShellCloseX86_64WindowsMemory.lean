import Proofs.Discv5ShellCloseX86_64WindowsReplay

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.Windows (Context)
open Discv5.ShellClose.X86_64.MacOS (Writes wordWrites)
open Discv5.Bucket.X86_64 (spillAddress spillRegister spills writeN_outside read_word_unchanged read_write_word)
open Discv5.ENREndpoint.X86_64 (region_offset)

theorem slotNat {g : Grants} {targets : ImportTargets} {c : Context}
    {s : Cpu} (entry : Entry g targets c s) (n : Nat) (fit : n ≤ 12) :
    (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
  have enough := entry.enoughStack
  have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]

theorem slotInside {g : Grants} {targets : ImportTargets} {c : Context}
    {s : Cpu} (entry : Entry g targets c s) {n j : Nat}
    (positive : 0 < n) (fit : n ≤ 12) (byte : j < 8) :
    (frame s).Contains (spillAddress s n + BitVec.ofNat 64 j) := by
  have high := s.regs.rsp.isLt
  have low := entry.enoughStack
  have base := slotNat entry 12 (by decide)
  change (frame s).base.toNat ≤ _ ∧ _ < (frame s).base.toNat + 96
  rw [show (frame s).base.toNat = s.regs.rsp.toNat - 8*12 from base, BitVec.toNat_add, slotNat entry n fit,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem stackWrites {g : Grants} {targets : ImportTargets} {c : Context}
    {s : Cpu} (entry : Entry g targets c s) (m : Mem) (n : Nat) (value : Val)
    (positive : 0 < n) (fit : n ≤ 12) :
    Writes (allowedWrites s) m (m.writeSize .q (spillAddress s n) value) :=
  wordWrites m _ value (fun _ used => ⟨frame s, by simp [allowedWrites], slotInside entry positive fit used⟩)

theorem spillsWrites {g : Grants} {targets : ImportTargets} {c : Context}
    {s : Cpu} (entry : Entry g targets c s) (n : Nat) (fit : n ≤ 6) :
    Writes (allowedWrites s) s.mem (spills s n) := by
  induction n with
  | zero => exact .refl _ _
  | succ n ih =>
    exact (ih (by omega)).trans (stackWrites entry _ (n+1) _ (by omega) (by omega))

theorem spillOut {g : Grants} {targets : ImportTargets} {c : Context}
    {s : Cpu} (entry : Entry g targets c s) (n : Nat) (fit : n ≤ 6) :
    ∀ a, ¬ (frame s).Contains a → (spills s n).read a = s.mem.read a := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro a no
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega) _ no]
    intro j hj same
    exact no (same ▸ slotInside entry (by omega : 0 < n+1) (by omega : n+1 ≤ 12) hj)

theorem wordApart {m : Mem} {a b value : Val} (unshared : ∀ i < 8, ∀ j < 8,
    a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    (m.writeSize .q b value).readSize .q a = m.readSize .q a := by
  apply read_word_unchanged
  intro i fit
  exact writeN_outside _ _ _ _ 8 (fun j hj same => unshared i fit j hj same)

theorem stackWordApart {g : Grants} {targets : ImportTargets} {c : Context}
    {s : Cpu} (entry : Entry g targets c s)
    {n m i j : Nat} (nPos : 0 < n) (mPos : 0 < m) (nFit : n ≤ 12) (mFit : m ≤ 12)
    (distinct : n ≠ m) (iFit : i < 8) (jFit : j < 8) :
    spillAddress s n + BitVec.ofNat 64 i ≠ spillAddress s m + BitVec.ofNat 64 j := by
  intro eq
  have same := congrArg BitVec.toNat eq
  have high := s.regs.rsp.isLt
  have enough := entry.enoughStack
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at same
  rw [slotNat entry n nFit, slotNat entry m mFit,
    Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at same
  omega

theorem Ambient.trans {s t u : Cpu} (a : Ambient s t) (b : Ambient t u) : Ambient s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

structure SavedSpills (s u : Cpu) : Prop where
  words : ∀ k < 6, u.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (spillRegister k)
  ambient : Ambient s u

theorem savedSpill {g : Grants} {targets : ImportTargets} {c : Context}
    {s : Cpu} (entry : Entry g targets c s) (n : Nat) (fit : n ≤ 6)
    {k : Nat} (used : k < n) :
    (spills s n).readSize .q (spillAddress s (k+1)) = s.regs.get (spillRegister k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases last : k = n
    · subst k
      exact read_write_word _ _ _
    · have apart : (s₁ : Nat) → s₁ < 8 → (s₂ : Nat) → s₂ < 8 →
          spillAddress s (k+1) + BitVec.ofNat 64 s₁ ≠
          spillAddress s (n+1) + BitVec.ofNat 64 s₂ :=
        fun _ i _ j => stackWordApart entry (by omega) (by omega) (by omega) (by omega) (by omega) i j
      rw [wordApart apart]
      exact ih (by omega) (by omega)

end Discv5.ShellClose.X86_64.Windows
