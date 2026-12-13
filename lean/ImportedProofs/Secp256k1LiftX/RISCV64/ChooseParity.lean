import ImportedProofs.Secp256k1LiftX.RISCV64.SetOperand

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (observations DataGrants)

def storedOne (s : CPU) : CPU := OperandSetup.one.after s
def decodedY (s : CPU) : CPU := FieldSite.decode.fieldAfter (storedOne s)
def parityDecision (s : CPU) : CPU := run parityCode (decodedY s)

def parityMatches (s : CPU) : Prop :=
  rootCandidate (coordinateInput s).value % 2 = (tagInput s).toNat % 2

instance (s : CPU) : Decidable (parityMatches s) := inferInstanceAs (Decidable (_ = _))

def parityTrace (events : List (List Access)) (s : CPU) : List (List Access) :=
  ((events ++ observations WriteSite.one.code s) ++ FieldSite.decode.call.fieldEvents FieldSite.decode.op (storedOne s)) ++
    observations parityCode (decodedY s)

structure ParityReady (s before : CPU) (events : List (List Access)) : Prop where
  state : WorkingState s (parityDecision before) (parityTrace events before)
  pc : (parityDecision before).pc = s.pc + if parityMatches s then 0x26e#64 else 0x25a#64
  x : (FieldSlot.x.contents s (parityDecision before)).value = encodeMont prime (coordinateInput s).value
  y : ((FieldSlot.work 272).contents s (parityDecision before)).value =
    encodeMont prime (rootCandidate (coordinateInput s).value)

  decode : FieldPointers s (storedOne before) .decode
  gatePC : (decodedY before).pc = s.pc + BitVec.ofNat 64 0x24c
  gateSP : (decodedY before).reg 2 = s.reg 2 - 304#64

private theorem parity_data (s : CPU) (read : (Access.read (s.reg 2 + 96#64) .double).permitted s.mem = true) :
    DataGrants parityCode s := by
  change ([Access.read (s.reg 2 + 96#64) .double].all _ = true) ∧ _
  refine ⟨by simpa only [List.all_cons, List.all_nil, Bool.and_true] using read, ?_⟩
  repeat' constructor

private theorem low_value (words : Words) : words.value % 2 = words.low.toNat % 2 := by
  unfold Words.value Crypto.P256.ModAdd.B
  omega

private theorem low_bit {a b : BitVec 64} : a.getLsbD 0 = b.getLsbD 0 ↔ a.toNat % 2 = b.toNat % 2 := by
  simp only [BitVec.getLsbD, Nat.testBit_zero]
  by_cases aOne : a.toNat % 2 = 1 <;> by_cases bOne : b.toNat % 2 = 1 <;>
    simp [aOne, bOne] <;> omega

private theorem point_x_valid {s : CPU} (c : EntryResources s) : (FieldSlot.x.region s).Valid := by
  have eq : FieldSlot.x.region s = regionSlice (outputAt s) 0 32 := by simp [FieldSlot.region, regionSlice, outputAt]
  rw [eq]
  exact regionSlice_valid _ _ _ c.outputRead.extent (by change 32 ≤ 96; decide)

attribute [local irreducible] FieldSite.fieldAfter

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem select_parity {s : CPU} {resources : PowerResources s (computedRadicand s)} {t : CPU}
    (ck : CandidateChecked s resources t) (positive : validRoot s) (c : EntryResources s) (constants : Constants s) :
    ParityReady s (passedGate t) (squareTrace resources t) := by
  let b := passedGate t
  have location : b.pc = s.pc + BitVec.ofNat 64 WriteSite.one.offset := by
    change (passedGate t).pc = _
    rw [ck.pc, if_pos positive]
    rfl
  have stored := ck.state.set_operand c .one location
  let a := storedOne b
  have go : a.pc = s.pc + BitVec.ofNat 64 CallSite.decode.startOffset := by
    rw [show a.pc = _ from stored.pc, show b.pc = _ from location, BitVec.add_assoc]
    rfl
  have written : ((FieldSlot.work 336).contents s a).value = 1 := by
    exact (congrArg Words.value stored.value).trans (by decide +kernel)
  have frame := c.stackRead.extent
  have yStored : ((FieldSlot.work 272).contents s a).value =
      encodeMont prime (rootCandidate (coordinateInput s).value) := by
    have keep := stored.keeps_slot (.work 272) (regionSlice_valid _ _ _ frame (by change 304 ≤ 512; decide))
      (fun p h => regionSlices_disjoint _ 272 32 336 32 frame (by decide) (by change 368 ≤ 512; decide) p ⟨h.2, h.1⟩)
    exact (congrArg Words.value keep).trans ck.y
  have xStored : (FieldSlot.x.contents s a).value = encodeMont prime (coordinateInput s).value := by
    have keep := stored.keeps_slot .x (point_x_valid c) (disjoint_subsets c.stackOutput
      (regionSlice_inside _ 336 32 frame (by change 368 ≤ 512; decide)) c.x_inside)
    exact (congrArg Words.value keep).trans ck.x
  have decoded := stored.state.run_field c .decode go constants.modulus constants.inverse
    (show ((FieldSlot.work 272).contents s a).value < prime from yStored ▸ Nat.mod_lt _ prime_pos)
    (show ((FieldSlot.work 336).contents s a).value < prime from written ▸ (by decide +kernel))
  have w := stored.state.after_field c decoded
  let d := decodedY b
  have pcd : d.pc = s.pc + BitVec.ofNat 64 0x24c := decoded.pc
  have decodedValue : ((FieldSlot.work 304).contents s d).value = rootCandidate (coordinateInput s).value := by
    have result := decoded.value
    change ((FieldSlot.work 304).contents s d).value = multiply
      ((FieldSlot.work 272).contents s a).value ((FieldSlot.work 336).contents s a).value at result
    rw [result, yStored, written, parity_operand]
  have c19 : d.reg 19 = (tagInput s).zeroExtend 64 :=
    decoded.parity.trans (stored.parity.trans ck.parity)
  have branch : matchingParity d ↔ parityMatches s := by
    unfold matchingParity parityMatches
    rw [low_bit, c19]
    have word : d.mem.read64 (d.reg 2 + 96#64) = ((FieldSlot.work 304).contents s d).low := by
      change d.mem.read64 (d.reg 2 + 96#64) = d.mem.read64 ((stackAt s).base + 304#64)
      rw [show d.reg 2 = _ from w.stack]
      exact congrArg d.mem.read64 (stackAddress s 96).symm
    rw [word, ← low_value, decodedValue, BitVec.zeroExtend, BitVec.toNat_setWidth]
    have bound := (tagInput s).isLt
    change rootCandidate (coordinateInput s).value % 2 = (tagInput s).toNat % 2 ^ 64 % 2 ↔ _
    rw [Nat.mod_eq_of_lt (by omega : (tagInput s).toNat < 2 ^ 64)]
  have readable : (Access.read (d.reg 2 + 96#64) .double).permitted d.mem = true := by
    rw [show d.reg 2 = _ from w.stack, ← stackAddress s 96]
    exact w.replay.keeps_access _ (c.stackRead.window 304 (by decide) (by change 312 ≤ 512; decide))
  have replay := (c.ready.after w.replay).replay (parity_code_checked s.pc) pcd (parity_data d readable)
  obtain ⟨pc, memory, sp, out, pool, _⟩ := parity_gate d
  let v := parityDecision b
  refine ⟨⟨w.replay.append replay, sp.trans w.stack, out.trans w.output, pool.trans w.pool, ?_, ?_, ?_⟩, ?_, ?_, ?_, ⟨go, stored.state.stack, stored.state.output, stored.state.pool⟩, pcd, w.stack⟩
  · intro p a b
    rw [show v.mem = d.mem from memory]
    exact w.cells p a b
  · intro _ p a b
    rw [show v.mem = d.mem from memory]
    exact w.beforePublication rfl p a b
  · intro p save
    rw [show v.mem = d.mem from memory]
    exact w.saved p save
  · change (run parityCode d).pc = _
    rw [pc, show d.pc = _ from pcd]
    by_cases same : parityMatches s
    · rw [if_pos same, if_pos (branch.mpr same), BitVec.add_assoc]; rfl
    · rw [if_neg same, if_neg (fun h => same (branch.mp h)), BitVec.add_assoc]; rfl
  · have kept := decoded.keeps_slot .x (point_x_valid c)
      (disjoint_subsets c.stackOutput (regionSlice_inside _ 176 32 frame (by change 208 ≤ 512; decide)) c.x_inside)
      (disjoint_subsets c.stackOutput (regionSlice_inside _ 304 32 frame (by change 336 ≤ 512; decide)) c.x_inside)
    change (Crypto.P256.ModAdd.RISCV64.readLimbs v.mem (FieldSlot.x.region s).base).value = _
    rw [show v.mem = _ from memory]
    exact (congrArg Words.value kept).trans xStored
  · have kept := decoded.keeps_slot (.work 272) (regionSlice_valid _ _ _ frame (by change 304 ≤ 512; decide))
      (regionSlices_disjoint _ 176 32 272 32 frame (by decide) (by change 304 ≤ 512; decide))
      (fun p h => regionSlices_disjoint _ 272 32 304 32 frame (by decide) (by change 336 ≤ 512; decide) p ⟨h.2, h.1⟩)
    change (Crypto.P256.ModAdd.RISCV64.readLimbs v.mem (FieldSlot.region s (.work 272)).base).value = _
    rw [show v.mem = _ from memory]
    exact (congrArg Words.value kept).trans yStored

end Discv5.Imported.Secp256k1LiftX.RISCV64
