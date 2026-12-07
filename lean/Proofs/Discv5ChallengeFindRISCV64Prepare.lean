import Proofs.Discv5ChallengeFindRISCV64Data
import Proofs.Discv5ChallengeFindRISCV64Spills

namespace Discv5.ChallengeFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr saved_put word_regs push_pc push_sp push_mem)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

structure LoopState (p : Placement) (initial : Machine) (base : Address)
    (site : Fin 76) (s : Machine) (index count : Nat) : Prop where
  cursor : Cursor p initial base site s
  needle : s.regs.get? .x9 = some (RISCV64.needle initial)
  endpoint : s.regs.get? .x18 = some (RISCV64.endpoint initial)
  slot : s.regs.get? .x20 = some (slotAddress (table p initial) index)
  count : s.regs.get? .x21 = some (BitVec.ofNat 64 count)
  clock : s.regs.get? .x23 = some (RISCV64.clock p initial + 1#64)
  fallback : s.regs.get? .x19 = some (any initial)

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
    let i : Fin 76 := ⟨n + 1, by omega⟩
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

def inputTrace (s : Machine) (base : Address) : List Access :=
  spillsTrace s base 13 (by decide) ++ [event base 14, event base 15, event base 16, event base 17]

def clockTrace (s : Machine) (base : Address) : List Access :=
  [event base 18 (clockAddress s), event base 19, event base 20 (context s)]

def seedTrace (base : Address) : List Access :=
  [event base 21, event base 22, event base 23, event base 24, event base 25]

def prepareTrace (s : Machine) (base : Address) : List Access :=
  inputTrace s base ++ clockTrace s base ++ seedTrace base

theorem prepare_inputs {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t, BodyReplay base (link s) s (inputTrace s base) t ∧ Cursor p s base 18 t ∧
      t.regs.get? .x26 = some (scratch s) ∧ t.regs.get? .x9 = some (needle s) ∧
      t.regs.get? .x18 = some (endpoint s) ∧ t.regs.get? .x19 = some (any s) ∧
      t.mem = (spillMemory p s 13).mem := by
  let u := pushState p s base 13
  have c14 : Cursor p s base 14 u := ⟨prologue_frame entry 13 (by decide),
    push_pc _ _ _ _, push_sp _ _ _ _, fun i hi => saved_word entry (push_mem _ _ _ _) i hi⟩
  have scratchReg : Gpr.read (prepared base 14 u) .x10 = some (scratch s) := by
    change (put u .nextPC _).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide), push_argument _ _ _ _ _ (.inl rfl)]
    exact entry.contextReg
  obtain ⟨h14, c15⟩ := c14.sumAt (j := 15) entry .x26 .zero .x10 0 (scratch s) rfl scratchReg rfl rfl
  have needleReg : Gpr.read (prepared base 15 (writeAdvance base 14 u .x26 (0#64 + scratch s) (sitePC base 15)))
      .x11 = some (needle s) := by
    simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other]
    rw [push_argument _ _ _ _ _ (.inr (.inl rfl))]
    exact entry.rightReg
  obtain ⟨h15, c16⟩ := c15.sumAt (j := 16) entry .x9 .zero .x11 0 (needle s) rfl needleReg rfl rfl
  let first := writeAdvance base 15 (writeAdvance base 14 u .x26 (0#64 + scratch s) (sitePC base 15))
      .x9 (0#64 + needle s) (sitePC base 16)
  have epReg : Gpr.read (prepared base 16 first) .x12 = some (endpoint s) := by
    have original := push_argument p s base 13 .x12 (.inr (.inr (.inl rfl)))
    simpa (config := {decide := true}) only [u, prepared, first, writeAdvance, Gpr.read, Gpr.write,
      read_put_other, original] using entry.endpointReg
  obtain ⟨h16, c17⟩ := c16.sumAt (j := 17) entry .x18 .zero .x12 0 (endpoint s) rfl epReg rfl rfl
  let ep := writeAdvance base 16 first .x18 (0#64 + endpoint s) (sitePC base 17)
  have fallbackReg : Gpr.read (prepared base 17 ep) .x13 = some (any s) := by
    have original := push_argument p s base 13 .x13 (.inr (.inr (.inr rfl)))
    simpa (config := {decide := true}) only [u, prepared, ep, first, writeAdvance, Gpr.read, Gpr.write,
      read_put_other, original] using entry.fallbackReg
  obtain ⟨h17, c18⟩ := c17.sumAt (j := 18) entry .x19 .zero .x13 0 (any s) rfl fallbackReg rfl rfl
  let mode := writeAdvance base 17 ep .x19 (0#64 + any s) (sitePC base 18)
  have sr : mode.regs.get? .x26 = some (scratch s) := by
    simp (config := {decide := true}) only [mode, ep, first, writeAdvance, Gpr.write, prepared, read_put_other, read_put, BitVec.zero_add]
  refine ⟨mode, (pushes entry 13 (by decide)).append (h14.append (h15.append (h16.append h17))),
    c18, sr, ?_, ?_, ?_, push_mem _ _ _ _⟩
  · simp (config := {decide := true}) only [mode, ep, first, writeAdvance, prepared, Gpr.write, read_put, read_put_other]
    change some (0#64 + needle s) = _
    rw [BitVec.zero_add]
  · simp (config := {decide := true}) only [mode, ep, first, writeAdvance, prepared, Gpr.write, read_put, read_put_other]
    change some (0#64 + endpoint s) = _
    rw [BitVec.zero_add]
  · simp (config := {decide := true}) only [mode, ep, first, writeAdvance, prepared, Gpr.write, read_put, read_put_other]
    change some (0#64 + any s) = _
    rw [BitVec.zero_add]

theorem prepare_words {p : Placement} {s mode : Machine} {base : Address} (entry : Entry p s base)
    (c18 : Cursor p s base 18 mode) (sr : mode.regs.get? .x26 = some (scratch s)) :
    ∃ t, BodyReplay base (link s) mode (clockTrace s base) t ∧ Cursor p s base 21 t ∧
      t.regs.get? .x5 = some (statePointer p s) ∧ t.regs.get? .x23 = some (clock p s + 1#64) ∧
      t.regs.get? .x9 = mode.regs.get? .x9 ∧ t.regs.get? .x18 = mode.regs.get? .x18 ∧
      t.regs.get? .x19 = mode.regs.get? .x19 ∧ t.mem = mode.mem := by
  obtain ⟨h18, c19⟩ := clockAt entry c18 sr
  obtain ⟨h19, c20⟩ := c19.addAt (j := 20) entry .x23 .x23 (clock p s) 1
    (by simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]) rfl rfl
  have stillScratch :
      (writeAdvance base 19 (writeAdvance base 18 mode .x23 (clock p s) (sitePC base 19))
        .x23 (clock p s + 1#64) (sitePC base 20)).regs.get? .x26 = some (scratch s) := by
    simpa (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other] using sr
  obtain ⟨h20, c21⟩ := contextAt entry c20 stillScratch
  refine ⟨_, h18.append (h19.append h20), c21, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put, read_put_other]
  rfl

theorem prepare_seed {p : Placement} {s start : Machine} {base : Address} (entry : Entry p s base)
    (c21 : Cursor p s base 21 start) (context : start.regs.get? .x5 = some (statePointer p s)) :
    ∃ t, BodyReplay base (link s) start (seedTrace base) t ∧ Cursor p s base 26 t ∧
      t.regs.get? .x20 = some (slotAddress (table p s) 0) ∧ t.regs.get? .x21 = some (BitVec.ofNat 64 slotCount) ∧
      t.regs.get? .x22 = some 0#64 ∧ t.regs.get? .x23 = start.regs.get? .x23 ∧
      t.regs.get? .x9 = start.regs.get? .x9 ∧ t.regs.get? .x18 = start.regs.get? .x18 ∧
      t.regs.get? .x19 = start.regs.get? .x19 ∧ t.mem = start.mem := by
  obtain ⟨h21, c22⟩ := c21.upperAt (j := 22) entry .x17 0x38 rfl rfl
  obtain ⟨h22, c23⟩ := c22.addAt (j := 23) entry .x17 .x17 0x38000 (-592)
    (by simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]) rfl rfl
  obtain ⟨h23, c24⟩ := c23.sumAt (j := 24) entry .x20 .x5 .x17 (statePointer p s) 0x37db0
    (by simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, context])
    (by simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]) rfl rfl
  obtain ⟨h24, c25⟩ := c24.addAt (j := 25) entry .x22 .zero 0 0 rfl rfl rfl
  obtain ⟨h25, c26⟩ := c25.addAt (j := 26) entry .x21 .zero 0 32 rfl rfl rfl
  refine ⟨_, h21.append (h22.append (h23.append (h24.append h25))), c26, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other, read_put]
  change some (table p s) = some (table p s + 0#64)
  rw [BitVec.add_zero]

theorem prepare {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t, BodyReplay base (link s) s (prepareTrace s base) t ∧ LoopState p s base 26 t 0 slotCount ∧
      t.regs.get? .x22 = some 0#64 ∧ t.mem = (spillMemory p s 13).mem := by
  obtain ⟨a, first, c18, scratch, id, ep, option, mem⟩ := prepare_inputs entry
  obtain ⟨b, words, c21, context, clock, id', ep', option', mem'⟩ := prepare_words entry c18 scratch
  obtain ⟨t, tail, c26, slot, count, spare, clk, id'', ep'', option'', mem''⟩ := prepare_seed entry c21 context
  refine ⟨t, ?_, ⟨c26, id''.trans (id'.trans id), ep''.trans (ep'.trans ep), slot, count, clk.trans clock,
    option''.trans (option'.trans option)⟩, spare, mem''.trans (mem'.trans mem)⟩
  simpa only [prepareTrace, List.append_assoc] using first.append (words.append tail)

end Discv5.ChallengeFind.RISCV64
