import Proofs.Discv5LocalRecordRISCV64Scalar
import Proofs.Discv5LocalRecordRISCV64Spills

namespace Discv5.LocalRecord.RISCV64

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

theorem pushes {p : Placement} {initial : Machine} {base : Address} (entry : Entry p initial base)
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
    let i : Fin 46 := ⟨n + 1, by omega⟩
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

def savedState (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 14 (afterSave p s base) .x9 (stateRoot s) (sitePC base 15)

def savedBuffer (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 15 (savedState p s base) .x18 (bufferRoot s) (sitePC base 16)

def failureCode (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 16 (savedBuffer p s base) .x10 1 (sitePC base 17)

def lengthLoaded (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 17 (failureCode p s base) .x19 (lengthWord p s) (sitePC base 18)

def sizeLoaded (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 18 (lengthLoaded p s base) .x5 (sizeWord p s) (sitePC base 19)

def prepareTrace (s : Machine) (base : Address) : List Access :=
  spillsTrace s base 13 (by decide) ++
    [event base 14, event base 15, event base 16, event base 17 (lengthField s), event base 18 (bufferRoot s)]

theorem prepare {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    BodyReplay base (link s) s (prepareTrace s base) (sizeLoaded p s base) ∧
      Cursor p s base 19 (sizeLoaded p s base) := by
  have c14 : Cursor p s base 14 (afterSave p s base) :=
    ⟨prologue_frame entry 13 (by decide), push_pc p s base 13, push_sp p s base 13, push_mem p s base 13⟩
  have known10 : Gpr.read (prepared base 14 (afterSave p s base)) .x10 = some (stateRoot s) := by
    simp only [Gpr.read, prepared, read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC), afterSave,
      push_argument _ _ _ _ _ (.inl rfl), entry.stateReg]
  obtain ⟨a, c15⟩ := c14.sumAt (j := 15) entry .x9 .zero .x10 0 _ rfl known10 rfl rfl
  rw [show (0 : Address) + stateRoot s = stateRoot s from BitVec.zero_add _] at a c15
  have here15 : Cursor p s base 15 (savedState p s base) := c15
  have known11 : Gpr.read (prepared base 15 (savedState p s base)) .x11 = some (bufferRoot s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, savedState, writeAdvance, Gpr.write,
      read_put_other, afterSave, push_argument _ _ _ _ _ (.inr (.inl rfl)), entry.bufferReg]
  obtain ⟨b, c16⟩ := here15.sumAt (j := 16) entry .x18 .zero .x11 0 _ rfl known11 rfl rfl
  rw [show (0 : Address) + bufferRoot s = bufferRoot s from BitVec.zero_add _] at b c16
  have here16 : Cursor p s base 16 (savedBuffer p s base) := c16
  obtain ⟨c, c17⟩ := here16.addAt (j := 17) entry .x10 .zero 0 1 rfl rfl rfl
  have here17 : Cursor p s base 17 (failureCode p s base) := c17
  have source17 : Gpr.read (prepared base 17 (failureCode p s base)) .x9 = some (stateRoot s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, failureCode, savedBuffer, savedState,
      writeAdvance, Gpr.write, read_put_other, read_put]
  have obs17 : observed (failureCode p s base) (sitePC base 17) (siteAt 17) = event base 17 (lengthField s) := by
    have raw : (failureCode p s base).regs.get? .x9 = some (stateRoot s) := by
      simpa only [Gpr.read, prepared, read_put_other _ _ _ _ (by decide : Register.x9 ≠ .nextPC)] using source17
    unfold observed event
    congr 1
    change ((failureCode p s base).regs.get? .x9).getD 0 + 184#64 = lengthField s
    rw [raw]
    rfl
  have lenSpan : Span (lengthLoan s) (lengthField s) 8 := by
    have h := bounded_span entry.lengthValid (off := 0) (n := 8) (by decide : 0 + 8 ≤ 8)
    simpa only [BitVec.add_zero] using h
  obtain ⟨d, c18⟩ := here17.loadAt (j := 18) entry .x19 .x9 (stateRoot s) 184 (lengthField s) rfl
    source17 (fun j hj => .inl (lenSpan j hj))
    entry.lengthAligned rfl rfl obs17
  have here18 : Cursor p s base 18 (lengthLoaded p s base) := c18
  have source18 : Gpr.read (prepared base 18 (lengthLoaded p s base)) .x18 = some (bufferRoot s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, lengthLoaded, failureCode, savedBuffer,
      writeAdvance, Gpr.write, read_put_other, read_put]
  have obs18 : observed (lengthLoaded p s base) (sitePC base 18) (siteAt 18) = event base 18 (bufferRoot s) := by
    have raw : (lengthLoaded p s base).regs.get? .x18 = some (bufferRoot s) := by
      simpa only [Gpr.read, prepared, read_put_other _ _ _ _ (by decide : Register.x18 ≠ .nextPC)] using source18
    unfold observed event
    congr 1
    change ((lengthLoaded p s base).regs.get? .x18).getD 0 + 0#64 = bufferRoot s
    rw [raw, BitVec.add_zero]
    rfl
  have sizeSpan : Span (sizeLoan s) (bufferRoot s) 8 := by
    have h := bounded_span entry.sizeValid (off := 0) (n := 8) (by decide : 0 + 8 ≤ 8)
    simpa only [BitVec.add_zero] using h
  obtain ⟨e, c19⟩ := here18.loadAt (j := 19) entry .x5 .x18 (bufferRoot s) 0 (bufferRoot s)
    (BitVec.add_zero _) source18 (fun j hj => .inr (.inl (sizeSpan j hj))) entry.bufferAligned rfl rfl obs18
  exact ⟨(pushes entry 13 (by decide)).append (a.append (b.append (c.append (d.append e)))), c19⟩

end Discv5.LocalRecord.RISCV64
