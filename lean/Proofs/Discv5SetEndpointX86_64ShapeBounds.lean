import Proofs.Discv5SetEndpointX86_64WrapperShape

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 7000
set_option maxHeartbeats 2000000
set_option Elab.async false

def StackBound (initial s : Cpu) : Prop :=
  initial.regs.rsp.toNat - 160 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat ≤ initial.regs.rsp.toNat

theorem shallow_child_nat {s initial : Cpu} (lower : 160 ≤ initial.regs.rsp.toNat)
    (child : s.regs.rsp = initial.regs.rsp - 80#64 ∨
      s.regs.rsp = (initial.regs.rsp - 80#64) + 8#64) : StackBound initial s := by
  have max := initial.regs.rsp.isLt
  have subtract : (initial.regs.rsp - 80#64).toNat = initial.regs.rsp.toNat - 80 := by
    rw [BitVec.toNat_sub_of_le (by change 80 ≤ initial.regs.rsp.toNat; omega)]
    rfl
  rcases child with child | child
  · rw [StackBound,child,subtract]
    omega
  · rw [StackBound,child,BitVec.toNat_add,subtract]
    have fit : initial.regs.rsp.toNat - 80 + (8#64).toNat < 2^64 := by
      change initial.regs.rsp.toNat - 80 + 8 < 2^64
      omega
    rw [Nat.mod_eq_of_lt fit]
    change initial.regs.rsp.toNat - 160 ≤ initial.regs.rsp.toNat - 80 + 8 ∧
      initial.regs.rsp.toNat - 80 + 8 ≤ initial.regs.rsp.toNat
    omega

theorem deep_child_nat {s initial : Cpu} (lower : 160 ≤ initial.regs.rsp.toNat)
    (child : s.regs.rsp = initial.regs.rsp - 160#64 ∨
      s.regs.rsp = (initial.regs.rsp - 160#64) + 8#64) : StackBound initial s := by
  have max := initial.regs.rsp.isLt
  have subtract : (initial.regs.rsp - 160#64).toNat = initial.regs.rsp.toNat - 160 := by
    rw [BitVec.toNat_sub_of_le (by change 160 ≤ initial.regs.rsp.toNat; omega)]
    rfl
  rcases child with child | child
  · rw [StackBound,child,subtract]
    omega
  · rw [StackBound,child,BitVec.toNat_add,subtract]
    have fit : initial.regs.rsp.toNat - 160 + (8#64).toNat < 2^64 := by
      change initial.regs.rsp.toNat - 160 + 8 < 2^64
      omega
    rw [Nat.mod_eq_of_lt fit]
    change initial.regs.rsp.toNat - 160 ≤ initial.regs.rsp.toNat - 160 + 8 ∧
      initial.regs.rsp.toNat - 160 + 8 ≤ initial.regs.rsp.toNat
    omega

theorem wrapper_shape_bound {initial s : Cpu} (lower : 160 ≤ initial.regs.rsp.toNat)
    (shape : WrapperShape initial s) : StackBound initial s ∨
      (s.rip = continuation initial ∧ s.regs.rsp = initial.regs.rsp + 8#64) := by
  cases shape with
  | caller i pc sp =>
    have bound := wrapper_depth_nat lower sp
    have depth := wrapper_depth_le i
    have fit : (BitVec.ofNat 64 (wrapperDepth i)).toNat ≤ initial.regs.rsp.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have upper : s.regs.rsp.toNat ≤ initial.regs.rsp.toNat := by
      rw [sp,BitVec.toNat_sub_of_le fit]
      omega
    exact Or.inl ⟨bound.1,upper⟩
  | entry pc sp => exact Or.inl (shallow_child_nat lower (Or.inl sp))
  | store pc sp => exact Or.inl (shallow_child_nat lower (Or.inl sp))
  | returned pc sp => exact Or.inr ⟨pc,sp⟩

theorem entry_shape_bound {initial child s : Cpu} (lower : 160 ≤ initial.regs.rsp.toNat)
    (childSP : child.regs.rsp = initial.regs.rsp - 80#64)
    (shape : EntryShape child s) : StackBound initial s := by
  cases shape with
  | caller i pc sp =>
    have bound := entry_depth_nat lower childSP sp
    have depth := entry_depth_le i
    have childNat : child.regs.rsp.toNat = initial.regs.rsp.toNat - 80 := by
      rw [childSP,BitVec.toNat_sub_of_le (by change 80 ≤ initial.regs.rsp.toNat; omega)]
      rfl
    have fit : (BitVec.ofNat 64 (entryDepth i)).toNat ≤ child.regs.rsp.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),childNat]
      omega
    have upper : s.regs.rsp.toNat ≤ initial.regs.rsp.toNat := by
      rw [sp,BitVec.toNat_sub_of_le fit,childNat]
      omega
    exact ⟨bound.1,upper⟩
  | copy pc sp =>
    have atSP : s.regs.rsp = initial.regs.rsp - 160#64 := by rw [sp,childSP]; bv_decide
    have bound := deepest_child_nat lower (Or.inl atSP)
    have upper : s.regs.rsp.toNat ≤ initial.regs.rsp.toNat := by
      rw [atSP,BitVec.toNat_sub_of_le (by change 160 ≤ initial.regs.rsp.toNat; omega)]
      omega
    exact ⟨bound.1,upper⟩
  | returned pc sp => exact shallow_child_nat lower (Or.inr (by rw [sp,childSP]))

end Discv5.SetEndpoint.X86_64
