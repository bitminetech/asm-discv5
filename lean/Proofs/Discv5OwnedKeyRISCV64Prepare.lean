import Proofs.Discv5OwnedKeyRISCV64Control
import Proofs.Discv5OwnedKeyRISCV64Spills

namespace Discv5.OwnedKey.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr saved_put word_regs push_pc push_sp push_mem)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

structure LoopState (p : Placement) (initial : Machine) (base : Address)
    (site : Fin 48) (s : Machine) (index count : Nat) : Prop where
  cursor : Cursor p initial base site s
  key : s.regs.get? .x9 = some (RISCV64.key initial)
  length : s.regs.get? .x18 = some (keyLength initial)
  row : s.regs.get? .x19 = some (rowAddress base index)
  count : s.regs.get? .x20 = some (BitVec.ofNat 64 count)

def spillsTrace (initial : Machine) (base : Address) : (n : Nat) → n ≤ 13 → List Access
  | 0, _ => [event base 0]
  | n + 1, fits => spillsTrace initial base n (by omega) ++
      [event base ⟨n + 1, by omega⟩ (spillSlot initial n)]

private theorem pushes {p : Placement} {initial : Machine} {base : Address} (entry : Entry p initial base)
    (n : Nat) (fits : n ≤ 13) :
    BodyReplay base (link initial) initial (spillsTrace initial base n fits) (pushState p initial base n) := by
  induction n with
  | zero =>
    have path := allocate_stack entry
    have obs : event base 0 = observed initial base (siteAt 0) := by
      unfold event sitePC observed
      change observe (base + 0#64) (siteAt 0) 0 = observe base (siteAt 0) 0
      rw [BitVec.add_zero]
    change BodyReplay base (link initial) initial [event base 0] (allocation initial base)
    rw [obs]
    exact path
  | succ n ih =>
    let i : Fin 48 := ⟨n + 1, by omega⟩
    have fit : n < 13 := by omega
    obtain ⟨off, _, op⟩ := spill_opcode n fit i rfl
    have pcEq : sitePC base i = slotPC base n := by
      unfold sitePC
      rw [off]
      rfl
    have addr : effectiveAddress (pushState p initial base n) (siteAt i) = spillSlot initial n := by
      unfold effectiveAddress
      rw [op]
      change ((pushState p initial base n).regs.get? .x2).getD 0 +
        (BitVec.ofNat 12 (8 * n)).signExtend 64 = _
      rw [push_sp]
      change (stack initial).base + (BitVec.ofNat 12 (8 * n)).signExtend 64 =
        (stack initial).base + BitVec.ofNat 64 (8 * n)
      congr 1
      have noSign : (BitVec.ofNat 12 (8 * n)).msb = false := by
        apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [BitVec.signExtend_eq_setWidth_of_msb_false noSign]
      exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
    have next := spill_one entry n fit
    change BodyReplay base (link initial) _ [observed _ (slotPC base n) (siteAt i)] _ at next
    have eventEq : observed (pushState p initial base n) (slotPC base n) (siteAt i) =
        event base i (spillSlot initial n) := by
      simp only [observed, addr, event, pcEq]
    rw [eventEq] at next
    exact (ih (by omega)).append next

private theorem push_argument (p : Placement) (s : Machine) (base : Address) (n : Nat)
    (r : Register) (input : r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13) :
    (pushState p s base n).regs.get? r = s.regs.get? r := by
  rcases input with rfl | rfl | rfl | rfl
  all_goals
    induction n with
    | zero => simp (config := {decide := true}) only [pushState, Discv5.Bucket.RISCV64.pushState,
        allocation, Discv5.Bucket.RISCV64.allocation, read_put_other]
    | succ n ih =>
      simp (config := {decide := true}) only [pushState, Discv5.Bucket.RISCV64.pushState, read_put_other,
        word_regs, ih]

def prepareTrace (s : Machine) (base : Address) : List Access :=
  spillsTrace s base 13 (by decide) ++
    [event base 14, event base 15, event base 16, event base 17, event base 18]

theorem prepare {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t, BodyReplay base (link s) s (prepareTrace s base) t ∧ LoopState p s base 19 t 0 6 := by
  let u := pushState p s base 13
  have c14 : Cursor p s base 14 u := ⟨prologue_frame entry 13 (by decide),
    push_pc _ _ _ _, push_sp _ _ _ _, push_mem _ _ _ _⟩
  have k : u.regs.get? .x10 = some (key s) :=
    (push_argument _ _ _ _ _ (.inl rfl)).trans entry.keyReg
  obtain ⟨h14, c15⟩ := c14.sumAt (j := 15) entry .x9 .zero .x10 0 (key s) rfl
    (by simpa (config := {decide := true}) only [prepared, Gpr.read, read_put_other] using k) rfl rfl
  have len : u.regs.get? .x11 = some (keyLength s) :=
    (push_argument _ _ _ _ _ (.inr (.inl rfl))).trans entry.lengthReg
  obtain ⟨h15, c16⟩ := c15.sumAt (j := 16) entry .x18 .zero .x11 0 (keyLength s) rfl
    (by simpa (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other] using len) rfl rfl
  obtain ⟨h16, c17⟩ := c16.auipcAt (j := 17) entry .x19 0 rfl rfl
  obtain ⟨h17, c18⟩ := c17.addAt (j := 18) entry .x19 .x19 (base + 32) 82
    (by
      simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
      change some (base + 32 + 0#64) = _
      rw [BitVec.add_zero]) rfl rfl
  obtain ⟨h18, c19⟩ := c18.addAt (j := 19) entry .x20 .zero 0 6 rfl rfl rfl
  refine ⟨_, (pushes entry 13 (by decide)).append (h14.append (h15.append (h16.append (h17.append h18)))),
    c19, ?_, ?_, ?_, ?_⟩
  all_goals simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put]
  · exact congrArg some (BitVec.zero_add _)
  · exact congrArg some (BitVec.zero_add _)
  · change some (base + 32 + 82) = some (base + 114 + 0#64)
    rw [BitVec.add_zero, BitVec.add_assoc]
    rfl

end Discv5.OwnedKey.RISCV64
