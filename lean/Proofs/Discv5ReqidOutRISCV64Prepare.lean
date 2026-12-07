import Proofs.Discv5ReqidOutRISCV64Data
import Proofs.Discv5ReqidOutRISCV64Spills

namespace Discv5.ReqidOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr saved_put word_regs push_pc push_sp push_mem)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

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
    let i : Fin 36 := ⟨n + 1, by omega⟩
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
    [event base 14, event base 15, event base 16, event base 17, event base 18,
      event base 19 (lengthAddress s)]

structure Arguments (p : Placement) (initial state : Machine) : Prop where
  destination : state.regs.get? .x10 = some (RISCV64.destination initial)
  source : state.regs.get? .x11 = some (RISCV64.source initial)
  length : state.regs.get? .x12 = some (RISCV64.length p initial)

theorem prepare {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t, BodyReplay base (link s) s (prepareTrace s base) t ∧ Cursor p s base 20 t ∧ Arguments p s t := by
  let u := pushState p s base 13
  have c14 : Cursor p s base 14 u := ⟨prologue_frame entry 13 (by decide),
    push_pc _ _ _ _, push_sp _ _ _ _, push_mem _ _ _ _⟩
  have sr : Gpr.read (prepared base 14 u) .x10 = some (scratch s) := by
    change (put u .nextPC _).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide), push_argument _ _ _ _ _ (.inl rfl)]
    exact entry.contextReg
  obtain ⟨h14, c15⟩ := c14.sumAt (j := 15) entry .x26 .zero .x10 0 (scratch s) rfl sr rfl rfl
  let t15 := writeAdvance base 14 u .x26 (0#64 + scratch s) (sitePC base 15)
  have c15' : Cursor p s base 15 t15 := c15
  obtain ⟨h15, c16⟩ := c15'.upperAt (j := 16) entry .x17 3 rfl rfl
  let t16 := writeAdvance base 15 t15 .x17 0x3000 (sitePC base 16)
  have c16' : Cursor p s base 16 t16 := c16
  have imm : Gpr.read (prepared base 16 t16) .x17 = some 0x3000 := by
    simp (config := {decide := true}) only [t16, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  obtain ⟨h16, c17⟩ := c16'.addAt (j := 17) entry .x17 .x17 0x3000 (-1272) imm rfl rfl
  let t17 := writeAdvance base 16 t16 .x17 0x2b08 (sitePC base 17)
  have c17' : Cursor p s base 17 t17 := c17
  have scratch17 : t17.regs.get? .x26 = some (scratch s) := by
    simp (config := {decide := true}) only [t17, t16, t15, prepared, writeAdvance,
      Gpr.write, read_put_other, read_put, BitVec.zero_add]
  have left : Gpr.read (prepared base 17 t17) .x26 = some (scratch s) :=
    (read_put_other _ _ _ _ (by decide)).trans scratch17
  have right : Gpr.read (prepared base 17 t17) .x17 = some 0x2b08 := by
    simp (config := {decide := true}) only [t17, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  obtain ⟨h17, c18⟩ := c17'.sumAt (j := 18) entry .x10 .x26 .x17 (scratch s) 0x2b08 left right rfl rfl
  let t18 := writeAdvance base 17 t17 .x10 (destination s) (sitePC base 18)
  have c18' : Cursor p s base 18 t18 := c18
  have scratch18 : Gpr.read (prepared base 18 t18) .x26 = some (scratch s) := by
    exact (read_put_other _ _ _ _ (by decide)).trans
      ((read_put_other _ _ _ _ (by decide)).trans
        ((read_put_other _ _ _ _ (by decide)).trans
          ((read_put_other _ _ _ _ (by decide)).trans scratch17)))
  obtain ⟨h18, c19⟩ := c18'.addAt (j := 19) entry .x11 .x26 (scratch s) 64 scratch18 rfl rfl
  let t19 := writeAdvance base 18 t18 .x11 (source s) (sitePC base 19)
  have c19' : Cursor p s base 19 t19 := c19
  have scratch19 : t19.regs.get? .x26 = some (scratch s) := by
    simpa (config := {decide := true}) only [t19, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other] using scratch18
  obtain ⟨h19, c20⟩ := lengthAt entry c19' scratch19
  let t := writeAdvance base 19 t19 .x12 (length p s) (sitePC base 20)
  have args : Arguments p s t := by
    constructor <;>
      simp (config := {decide := true}) only [t, t19, t18, prepared, writeAdvance, Gpr.write, read_put_other, read_put]
  have path := (pushes entry 13 (by decide)).append
    (h14.append (h15.append (h16.append (h17.append (h18.append h19)))))
  exact ⟨t, path, c20, args⟩

end Discv5.ReqidOut.RISCV64
