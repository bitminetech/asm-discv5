import Proofs.Discv5RequestMatchRISCV64Data
import Proofs.Discv5RequestMatchRISCV64Spills

namespace Discv5.RequestMatch.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr saved_put word_regs push_pc push_sp push_mem)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

structure LoopState (p : Placement) (initial : Machine) (base : Address)
    (site : Fin 60) (s : Machine) (index count : Nat) : Prop where
  cursor : Cursor p initial base site s
  needle : s.regs.get? .x9 = some (nodeId initial)
  requestId : s.regs.get? .x18 = some (query p initial).requestId
  kind : s.regs.get? .x19 = some (query p initial).kind
  scratch : s.regs.get? .x26 = some (RISCV64.scratch initial)
  slot : s.regs.get? .x20 = some (slotAddress (table p initial) index)
  count : s.regs.get? .x21 = some (BitVec.ofNat 64 count)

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
    let i : Fin 60 := ⟨n + 1, by omega⟩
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
    [event base 14, event base 15, event base 16, event base 17, event base 18 (context s),
      event base 19, event base 20, event base 21, event base 22]

theorem prepare {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t, BodyReplay base (link s) s (prepareTrace s base) t ∧ LoopState p s base 23 t 0 slotCount := by
  let u := pushState p s base 13
  have c14 : Cursor p s base 14 u := ⟨prologue_frame entry 13 (by decide),
    push_pc _ _ _ _, push_sp _ _ _ _, push_mem _ _ _ _⟩
  have sr : Gpr.read (prepared base 14 u) .x10 = some (scratch s) := by
    change (put u .nextPC _).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide), push_argument _ _ _ _ _ (.inl rfl)]
    exact entry.contextReg
  obtain ⟨h14, c15⟩ := c14.sumAt (j := 15) entry .x26 .zero .x10 0 (scratch s) rfl sr rfl rfl
  have id : u.regs.get? .x11 = some (nodeId s) :=
    (push_argument _ _ _ _ _ (.inr (.inl rfl))).trans entry.rightReg
  obtain ⟨h15, c16⟩ := c15.sumAt (j := 16) entry .x9 .zero .x11 0 (nodeId s) rfl
    (by simpa (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other] using id) rfl rfl
  have rid : u.regs.get? .x12 = some (query p s).requestId :=
    (push_argument _ _ _ _ _ (.inr (.inr (.inl rfl)))).trans entry.nonceReg
  obtain ⟨h16, c17⟩ := c16.sumAt (j := 17) entry .x18 .zero .x12 0 (query p s).requestId rfl
    (by simpa (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other] using rid) rfl rfl
  have ty : u.regs.get? .x13 = some (query p s).kind :=
    (push_argument _ _ _ _ _ (.inr (.inr (.inr rfl)))).trans entry.typeReg
  obtain ⟨h17, c18⟩ := c17.sumAt (j := 18) entry .x19 .zero .x13 0 (query p s).kind rfl
    (by simpa (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other] using ty) rfl rfl
  obtain ⟨h18, c19⟩ := contextAt entry c18 (by
    simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.write, read_put_other, read_put]
    change some (0#64 + scratch s) = some (scratch s)
    rw [BitVec.zero_add])
  obtain ⟨h19, c20⟩ := c19.upperAt (j := 20) entry .x17 0x39 rfl rfl
  obtain ⟨h20, c21⟩ := c20.addAt (j := 21) entry .x17 .x17 0x39000 (-336)
    (by simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]) rfl rfl
  obtain ⟨h21, c22⟩ := c21.sumAt (j := 22) entry .x20 .x5 .x17 (statePointer p s) 0x38eb0
    (by simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put])
    (by simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]) rfl rfl
  obtain ⟨h22, c23⟩ := c22.addAt (j := 23) entry .x21 .zero 0 32 rfl rfl rfl
  refine ⟨_, (pushes entry 13 (by decide)).append (h14.append (h15.append (h16.append (h17.append
    (h18.append (h19.append (h20.append (h21.append h22)))))))), c23, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    change some (0#64 + nodeId s) = some (nodeId s)
    rw [BitVec.zero_add]
  · simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    change some (0#64 + (query p s).requestId) = some (query p s).requestId
    rw [BitVec.zero_add]
  · simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    change some (0#64 + (query p s).kind) = some (query p s).kind
    rw [BitVec.zero_add]
  · simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    change some (0#64 + scratch s) = some (scratch s)
    rw [BitVec.zero_add]
  · simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    change some (table p s) = some (table p s + 0#64)
    rw [BitVec.add_zero]
  · simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put]

end Discv5.RequestMatch.RISCV64
