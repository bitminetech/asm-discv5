import Proofs.Discv5RequestMessageRISCV64Begin
import Proofs.Discv5RequestMessageRISCV64Stores
import Proofs.Discv5RequestMessageRISCV64LoadCursor
import Proofs.Discv5RequestMessageRISCV64StableData

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_at)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

structure PrefixResult (p : Placement) (initial : Machine) (base : Address) (s : Machine) : Prop where
  cursor : Cursor p initial base 24 s
  scratchReg : s.regs.get? .x26 = some (scratch initial)
  requestReg : s.regs.get? .x9 = some (request initial)
  payloadReg : s.regs.get? .x18 = some (source initial)
  destinationReg : s.regs.get? .x10 = some (source initial + 1#64)
  idReg : s.regs.get? .x11 = some (requestIdValue p initial)
  countReg : s.regs.get? .x12 = some 8
  stringTag : (view p s).byteAt (source initial) = 136#8

def prefixTrace (s : Machine) (base : Address) : List Access :=
  spillsTrace s base 13 (by decide) ++
    [event base 14, event base 15, event base 16, event base 17, event base 18,
      event base 19, event base 20 (source s), event base 21,
      event base 22 (request s + 104#64), event base 23]

theorem encoding_prefix {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t, CallerReplay base (link s) s (prefixTrace s base) t ∧ PrefixResult p s base t := by
  obtain ⟨t, entered, cursor, scratchReg, requestReg, sourceReg⟩ := enter_arguments entry
  let t19 := writeAdvance base 19 t .x5 (0#64 + (136 : BitVec 12).signExtend 64) (sitePC base 20)
  obtain ⟨s19, c19⟩ := cursor.addAt (j := 20) entry .x5 .zero 0 136 rfl rfl rfl
  have x5 : Gpr.read (prepared base 20 t19) .x5 = some 136#64 := by
    simp (config := {decide := true}) only [t19, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
  have x18 : Gpr.read (prepared base 20 t19) .x18 = some (source s) := by
    simp (config := {decide := true}) only [t19, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, sourceReg]
  have ownedSource : (temporary s).Contains (source s) := by
    have span := regionSpan (temporary_valid entry) (offset := 0) (width := 1) (by change 1 ≤ 37; decide)
    simpa only [temporary, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span 0 (by decide)
  have storeObs : observed t19 (sitePC base 20) (siteAt 20) = event base 20 (source s) := by
    have reg : t19.regs.get? .x18 = some (source s) := by
      exact (read_put_other t19 .nextPC .x18 _ (by decide)).symm.trans x18
    have address : effectiveAddress t19 (siteAt 20) = source s := by
      change (t19.regs.get? .x18).getD 0 + 0#64 = source s
      rw [reg, Option.getD_some, BitVec.add_zero]
    simp only [observed, event, address]
  let t20 := byteAdvance p base 20 t19 (source s) 136 (sitePC base 21)
  obtain ⟨s20, c20⟩ := c19.storeTemp (j := 21) entry 136 (source s) .x18 x5 x18 ownedSource rfl storeObs rfl
  have payloadPtr : Gpr.read (prepared base 21 t20) .x18 = some (source s) := by
    simp (config := {decide := true}) only [t20, byteAdvance, t19, prepared, Gpr.read, Gpr.write, writeAdvance,
      read_put_other, sourceReg, show ∀ m a b, (patchRAM m a b).regs = m.regs by intros; rfl]
  let t21 := writeAdvance base 21 t20 .x10 (source s + (1 : BitVec 12).signExtend 64) (sitePC base 22)
  obtain ⟨s21, c21⟩ := c20.addAt (j := 22) entry .x10 .x18 (source s) 1 payloadPtr rfl rfl
  have req : t21.regs.get? .x9 = some (request s) := by
    simp (config := {decide := true}) only [t21, t20, t19, byteAdvance, prepared, Gpr.write, writeAdvance,
      read_put_other, requestReg, show ∀ m a b, (patchRAM m a b).regs = m.regs by intros; rfl]
  have reqReady : Gpr.read (prepared base 22 t21) .x9 = some (request s) :=
    (read_put_other t21 .nextPC .x9 _ (by decide)).trans req
  have reqSpan := request_span entry (offset := 104) (width := 8) (by decide)
  have locate : (104 : BitVec 12).signExtend 64 = 104#64 := rfl
  have aligned : (request s + 104#64).toNat % 8 = 0 := aligned_add entry.requestAligned (n := 104) (by decide) (by decide)
  have loadObs : observed t21 (sitePC base 22) (siteAt 22) = event base 22 (request s + (104 : BitVec 12).signExtend 64) := by
    have address : effectiveAddress t21 (siteAt 22) = request s + (104 : BitVec 12).signExtend 64 := by
      change (t21.regs.get? .x9).getD 0 + (104 : BitVec 12).signExtend 64 = _
      rw [req, Option.getD_some]
    simp only [observed, event, address]
  let t22 := writeAdvance base 22 t21 .x11
    (extend_value false (mappedBytes (view p t21) (request s + 104#64) 8)) (sitePC base 23)
  obtain ⟨s22, c22⟩ := c21.loadAt (j := 23) entry .x11 .x9 (request s) 104 false 8
    (.inr (.inr rfl)) reqReady rfl rfl
    ⟨requestLoan s, by simp [inputs], reqSpan⟩ aligned loadObs
  obtain ⟨s23, c23⟩ := c22.addAt (j := 24) entry .x12 .zero 0 8 rfl rfl rfl
  let final := writeAdvance base 23 t22 .x12 (0#64 + (8 : BitVec 12).signExtend 64) (sitePC base 24)
  have preserveRegs : ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      final.regs.get? r = t.regs.get? r := by
    intro r pc npc f a0 a1 a2
    simp (disch := assumption) only [final, t22, t21, t20, t19, byteAdvance, prepared, Gpr.write, writeAdvance,
      read_put_other, pc, npc, f, a0, a1, a2, show ∀ m a b, (patchRAM m a b).regs = m.regs by intros; rfl]
  refine ⟨final, ?_, ⟨c23, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [prefixTrace, locate, List.append_assoc, List.singleton_append] using
      (((((entered.append s19).append s20).append s21).append s22).append s23)
  · exact (preserveRegs .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans scratchReg
  · exact (preserveRegs .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans requestReg
  · exact (preserveRegs .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans sourceReg
  · simp (config := {decide := true}) only [final, t22, t21, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
    rfl
  · have stable := read_stable entry c21.frame 8 ⟨requestLoan s, by simp [inputs], reqSpan⟩
    simp (config := {decide := true}) only [final, t22, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
    change some (extend_value false (mappedBytes (view p t21) (request s + 104#64) 8)) = some (requestIdValue p s)
    change mappedBytes (view p t21) (request s + 104#64) 8 =
      mappedBytes (view p s) (request s + 104#64) 8 at stable
    rw [stable]
    exact congrArg some (BitVec.signExtend_eq _)
  · simp (config := {decide := true}) only [final, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  · change (patchRAM (prepared base 20 t19) (p.physical (source s)) ((136#64).truncate 8)).mem[(p.physical (source s)).toNat]?.getD 0 = 136#8
    rw [patchRAM_at]
    rfl

end Discv5.RequestMessage.RISCV64
