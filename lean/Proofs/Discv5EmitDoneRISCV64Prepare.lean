import Proofs.Discv5EmitDoneRISCV64Scalar
import Proofs.Discv5EmitDoneRISCV64Spills

namespace Discv5.EmitDone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access observe savedGpr saved_put word_regs push_pc push_sp push_mem)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def spillsTrace (initial : Machine) (base : Address) : (n : Nat) → n ≤ 13 → List Access
  | 0, _ => [event base 0]
  | n + 1, fits => spillsTrace initial base n (by omega) ++
      [event base ⟨n + 1, by omega⟩ (spillSlot initial n)]

theorem pushes {p : Placement} {initial : Machine} {actual : Nat} {base : Address} (entry : Entry p actual initial base)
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
    let i : Fin 41 := ⟨n + 1, by omega⟩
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

theorem push_argument (p : Placement) (s : Machine) (base : Address) (n : Nat)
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

def afterSave (p : Placement) (s : Machine) (base : Address) : Machine := pushState p s base 13

def savedScratch (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 14 (afterSave p s base) .x26 (Discv5.Action.RISCV64.argScratch s) (sitePC base 15)

def savedTarget (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 15 (savedScratch p s base) .x9 (targetPointer s) (sitePC base 16)

def savedFound (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 16 (savedTarget p s base) .x18 (foundValue s) (sitePC base 17)

def actionKind (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 17 (savedFound p s base) .x11 3 (sitePC base 18)

def actionArguments (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 18 (actionKind p s base) .x12 56 (sitePC base 19)

def prepareTrace (s : Machine) (base : Address) : List Access :=
  spillsTrace s base 13 (by decide) ++ [event base 14, event base 15, event base 16, event base 17, event base 18]

theorem prepare {p : Placement} {s : Machine} {actual : Nat} {base : Address} (entry : Entry p actual s base) :
    BodyReplay base (link s) s (prepareTrace s base) (actionArguments p s base) ∧
    Cursor p s base 19 (actionArguments p s base) := by
  have c14 : Cursor p s base 14 (afterSave p s base) :=
    ⟨prologue_frame entry 13 (by decide), push_pc p s base 13, push_sp p s base 13, push_mem p s base 13⟩
  have known10 : Gpr.read (prepared base 14 (afterSave p s base)) .x10 =
      some (Discv5.Action.RISCV64.argScratch s) := by
    simp only [Gpr.read, prepared, read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC), afterSave,
      push_argument _ _ _ _ _ (.inl rfl), entry.scratchReg]
  obtain ⟨a, c15⟩ := c14.sumAt (j := 15) entry .x26 .zero .x10 0 _ rfl known10 rfl rfl
  rw [show (0 : Address) + Discv5.Action.RISCV64.argScratch s = Discv5.Action.RISCV64.argScratch s by exact BitVec.zero_add _] at a c15
  change Cursor p s base 15 (savedScratch p s base) at c15
  have known11 : Gpr.read (prepared base 15 (savedScratch p s base)) .x11 = some (targetPointer s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, savedScratch, writeAdvance, Gpr.write,
      read_put_other, afterSave, push_argument _ _ _ _ _ (.inr (.inl rfl)), entry.targetReg]
  obtain ⟨b, c16⟩ := c15.sumAt (j := 16) entry .x9 .zero .x11 0 _ rfl known11 rfl rfl
  rw [show (0 : Address) + targetPointer s = targetPointer s by exact BitVec.zero_add _] at b c16
  change Cursor p s base 16 (savedTarget p s base) at c16
  have known12 : Gpr.read (prepared base 16 (savedTarget p s base)) .x12 = some (foundValue s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, savedTarget, savedScratch, writeAdvance, Gpr.write,
      read_put_other, afterSave, push_argument _ _ _ _ _ (.inr (.inr (.inl rfl))), entry.foundReg]
  obtain ⟨c, c17⟩ := c16.sumAt (j := 17) entry .x18 .zero .x12 0 _ rfl known12 rfl rfl
  rw [show (0 : Address) + foundValue s = foundValue s by exact BitVec.zero_add _] at c c17
  change Cursor p s base 17 (savedFound p s base) at c17
  obtain ⟨d, c18⟩ := c17.addAt (j := 18) entry .x11 .zero 0 3 rfl rfl rfl
  change Cursor p s base 18 (actionKind p s base) at c18
  obtain ⟨e, c19⟩ := c18.addAt (j := 19) entry .x12 .zero 0 56 rfl rfl rfl
  exact ⟨(pushes entry 13 (by decide)).append (a.append (b.append (c.append (d.append e)))), c19⟩

end Discv5.EmitDone.RISCV64
