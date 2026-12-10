import Proofs.Discv5ShellCloseX86_64LinuxRun

namespace Discv5.ShellClose.X86_64.Linux

open X86 Discv5.Baseline

theorem patch_outside (m : Mem) (a p : Val) (byte : BitVec 8) (outside : p ≠ a) :
    (patchMemory m a byte).read p = m.read p := by
  cases m with
  | mk cells =>
    induction cells with
    | nil => simp [patchMemory, Mem.read, outside.symm]
    | cons head cells ih =>
      obtain ⟨q, v⟩ := head
      by_cases h : q = p
      · subst q
        simp [patchMemory, Mem.read, outside]
      · simpa [patchMemory, Mem.read, h] using ih

theorem patch_at (m : Mem) (a : Val) (byte : BitVec 8) :
    (patchMemory m a byte).read a = byte := by
  cases m with
  | mk cells =>
    induction cells with
    | nil => simp [patchMemory, Mem.read]
    | cons head cells ih =>
      obtain ⟨q, v⟩ := head
      by_cases h : q = a
      · subst q
        simp [patchMemory, Mem.read]
      · simpa [patchMemory, Mem.read, h] using ih

theorem patch_readN (m : Mem) (a p : Val) (byte : BitVec 8) (n : Nat)
    (outside : ∀ i < n, a ≠ p + BitVec.ofNat 64 i) :
    (patchMemory m a byte).readN p n = m.readN p n := by
  apply Mem.readN_congr
  intro i fits
  exact patch_outside _ _ _ _ (outside i fits).symm

theorem patch_writeN (m : Mem) (a p v : Val) (byte : BitVec 8) (n : Nat)
    (outside : ∀ i < n, a ≠ p + BitVec.ofNat 64 i) :
    (patchMemory m a byte).writeN p v n = patchMemory (m.writeN p v n) a byte := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    have head : a ≠ p := by simpa using outside 0 (by omega)
    have rest (i : Nat) (hi : i < n) : a ≠ p + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact outside (1+i) (by omega)
    have commute : (patchMemory m a byte).write p (v.setWidth 8) =
        patchMemory (m.write p (v.setWidth 8)) a byte := by
      simp [patchMemory, Mem.write, head.symm]
    simp only [Mem.writeN, commute]
    exact ih _ _ _ rest

end Discv5.ShellClose.X86_64.Linux
