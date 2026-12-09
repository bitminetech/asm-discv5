import Proofs.Discv5EmitFoundRISCV64Cache
import Proofs.Discv5EmitFoundRISCV64Spills

namespace Discv5.EmitFound.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.MsgFinish.RISCV64 (Gpr)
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
    let i : Fin 52 := ⟨n + 1, by omega⟩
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

def cacheHigh (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 15 (savedScratch p s base) .x17 12288#64 (sitePC base 16)

def cacheOffset (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 16 (cacheHigh p s base) .x17 10688#64 (sitePC base 17)

def cachePointer (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 17 (cacheOffset p s base) .x9 (byteList s) (sitePC base 18)

def cacheLengthWord (p : Placement) (s : Machine) : Address := mappedBytes (Discv5.Bucket.RISCV64.view p s) (lengthField s) 8

def savedLength (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 18 (cachePointer p s base) .x18 (cacheLengthWord p s) (sitePC base 19)

def lengthUnaligned (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 19 (savedLength p s base) .x12 (cacheLengthWord p s + 63#64) (sitePC base 20)

def actionSize (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 20 (lengthUnaligned p s base) .x12 (BitVec.ofNat 64 (length (cachedLength p s))) (sitePC base 21)

def actionArguments (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 21 (actionSize p s base) .x11 2#64 (sitePC base 22)

def prepareTrace (initial : Machine) (base : Address) : List Access :=
  spillsTrace initial base 13 (by decide) ++
    [event base 14, event base 15, event base 16, event base 17, event base 18 (lengthField initial),
      event base 19, event base 20, event base 21]

theorem prepare {p : Placement} {initial : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual initial base) :
    BodyReplay base (link initial) initial (prepareTrace initial base) (actionArguments p initial base) ∧
      Cursor p initial base 22 (actionArguments p initial base) := by
  have cursor : Cursor p initial base 14 (afterSave p initial base) :=
    ⟨prologue_frame entry 13 (by decide), push_pc p initial base 13, push_sp p initial base 13, push_mem p initial base 13⟩
  have scratchRead : Gpr.read (prepared base 14 (afterSave p initial base)) .x10 =
      some (Discv5.Action.RISCV64.argScratch initial) := by
    simp (config := {decide := true}) only [prepared, Gpr.read, read_put_other, afterSave,
      push_argument _ _ _ _ _ (.inl rfl), entry.scratchReg]
  obtain ⟨a, c14⟩ := cursor.sumAt (j := 15) entry .x26 .zero .x10 0 _ rfl scratchRead rfl rfl
  have identity : (0 : Address) + Discv5.Action.RISCV64.argScratch initial = Discv5.Action.RISCV64.argScratch initial := BitVec.zero_add _
  rw [identity] at a c14
  obtain ⟨b, c15⟩ := c14.upperAt (j := 16) entry .x17 3 rfl rfl
  have hi : Gpr.read (prepared base 16 (cacheHigh p initial base)) .x17 = some 12288#64 := by
    simp (config := {decide := true}) only [cacheHigh, prepared, writeAdvance, Gpr.read, Gpr.write,
      read_put_other, read_put]
  obtain ⟨c, c16⟩ := c15.addAt (j := 17) entry .x17 .x17 12288 (-1600) hi rfl rfl
  have r26 : Gpr.read (prepared base 17 (cacheOffset p initial base)) .x26 =
      some (Discv5.Action.RISCV64.argScratch initial) := by
    simp (config := {decide := true}) only [cacheOffset, cacheHigh, savedScratch, prepared, writeAdvance,
      Gpr.read, Gpr.write, read_put_other, read_put]
  have r17 : Gpr.read (prepared base 17 (cacheOffset p initial base)) .x17 = some 10688#64 := by
    simp (config := {decide := true}) only [cacheOffset, prepared, writeAdvance, Gpr.read, Gpr.write,
      read_put_other, read_put]
  obtain ⟨d, c17⟩ := c16.sumAt (j := 18) entry .x9 .x26 .x17 _ _ r26 r17 rfl rfl
  have pointer : (cachePointer p initial base).regs.get? .x9 = some (byteList initial) := by
    simp (config := {decide := true}) only [cachePointer, prepared, writeAdvance, Gpr.write, read_put_other, read_put]
  obtain ⟨e, c18⟩ := c17.loadCache (j := 19) entry .x18 16 pointer rfl rfl (length_span entry) (cache_aligned entry).2
  have lengthReg : Gpr.read (prepared base 19 (savedLength p initial base)) .x18 = some (cacheLengthWord p initial) := by
    simp (config := {decide := true}) only [savedLength, prepared, writeAdvance, Gpr.read, Gpr.write,
      read_put_other, read_put]
  obtain ⟨f, c19⟩ := c18.addAt (j := 20) entry .x12 .x18 _ 63 lengthReg rfl rfl
  have unaligned : Gpr.read (prepared base 20 (lengthUnaligned p initial base)) .x12 =
      some (cacheLengthWord p initial + 63#64) := by
    simp (config := {decide := true}) only [lengthUnaligned, prepared, writeAdvance, Gpr.read, Gpr.write,
      read_put_other, read_put]
  obtain ⟨g, c20⟩ := c19.maskAt (j := 21) entry .x12 .x12 _ (-8) unaligned rfl rfl
  have small : cachedLength p initial ≤ 328 := by have := entry.cacheExtent; omega
  have rounded : (cacheLengthWord p initial + 63#64) &&& ((-8 : BitVec 12).signExtend 64) =
      BitVec.ofNat 64 (length (cachedLength p initial)) := by
    change (cacheLengthWord p initial + 63#64) &&& (-8#64) = _
    have orig : BitVec.ofNat 64 (cachedLength p initial) = cacheLengthWord p initial := by
      unfold cachedLength cacheLengthWord
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simpa only [orig] using rounded_action_size small
  rw [rounded] at g c20
  obtain ⟨h, c21⟩ := c20.addAt (j := 22) entry .x11 .zero 0 2 rfl rfl rfl
  refine ⟨?_, c21⟩
  have first := ((pushes entry 13 (by decide)).append a).append b
  have middle := (((first.append c).append d).append e).append f
  simpa only [prepareTrace, List.append_assoc, List.singleton_append] using (middle.append g).append h

end Discv5.EmitFound.RISCV64
