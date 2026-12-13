import ImportedProofs.Secp256k1LiftX.RISCV64.StartBody

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open Crypto.P256.ModPow.RISCV64 (Readable Writable read_limbs_of_agreement)
open Crypto.P256.PointLoad.ARM64 (fieldValue)
open Crypto.P256.PointLoad.RISCV64 (fieldMemory fieldRun)

theorem outside_delta (r : Region) (valid : r.Valid) (p : Addr) (outside : ¬ r.Contains p) :
    r.bytes ≤ (p - r.base).toNat := by
  by_contra! h
  have member := caller_region_contains_offset r valid (p - r.base).toNat h
  have address : r.base + BitVec.ofNat 64 (p - r.base).toNat = p := by
    rw [BitVec.ofNat_toNat]
    change r.base + (p - r.base) = p
    bv_omega
  rw [address] at member
  exact outside member

theorem read_written (m : Arm64.Memory) (p : Addr) (w : Words) :
    readLimbs (writeLimbs m p w) p = w := by
  have words (i : Fin 4) := writeWords_word m p (wordAt w) 4 i.val i.isLt (by decide)
  have a := words 0
  rw [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] at a
  have b : (writeLimbs m p w).read64 (p + 8#64) = w.midLow := words 1
  have c : (writeLimbs m p w).read64 (p + 16#64) = w.midHigh := words 2
  have d : (writeLimbs m p w).read64 (p + 24#64) = w.high := words 3
  change Words.mk ((writeLimbs m p w).read64 p) _ _ _ = w
  rw [b, c, d]
  unfold writeLimbs
  rw [a]
  cases w
  rfl

theorem read_limbs_outside (m : Arm64.Memory) (r : Region) (valid : r.Valid) (size : r.bytes = 32)
    (w : Words) (p : Addr) (away : ¬ r.Contains p) :
    (writeLimbs m r.base w).cells p = m.cells p := by
  have delta := outside_delta r valid p away
  rw [size] at delta
  exact writeWords_outside _ _ _ 4 _ delta

def FieldSlot.contents (slot : FieldSlot) (initial now : CPU) : Words :=
  readLimbs now.mem (slot.region initial).base

def FieldSite.fieldAfter (k : FieldSite) (before : CPU) : CPU :=
  fieldRun k.op (k.call.entered before)

structure FieldOutcome (k : FieldSite) (initial before : CPU) : Prop where
  replay : Replay (images initial.pc) before (k.call.fieldEvents k.op before) (k.fieldAfter before)
  pc : (k.fieldAfter before).pc = k.call.resume initial.pc
  stack : (k.fieldAfter before).reg 2 = before.reg 2
  out : (k.fieldAfter before).reg 9 = before.reg 9
  input : (k.fieldAfter before).reg 18 = before.reg 18
  pool : (k.fieldAfter before).reg 27 = before.reg 27
  parity : (k.fieldAfter before).reg 19 = before.reg 19
  value : (k.result.contents initial (k.fieldAfter before)).value = fieldValue k.op prime
    (k.lhs.contents initial before).value (k.rhs.contents initial before).value
  cells : ∀ p, ¬ (multiplierScratch initial).Contains p → ¬ (k.result.region initial).Contains p →
    (k.fieldAfter before).mem.cells p = before.mem.cells p

theorem FieldOutcome.keeps_slot {k : FieldSite} {s t : CPU} (out : FieldOutcome k s t)
    (slot : FieldSlot) (valid : (slot.region s).Valid)
    (scratch : (multiplierScratch s).Disjoint (slot.region s))
    (result : (k.result.region s).Disjoint (slot.region s)) :
    slot.contents s (k.fieldAfter t) = slot.contents s t := by
  apply read_limbs_of_agreement _ _ _ valid (by cases slot <;> change 32 ≤ 32 <;> decide)
  intro p hit
  exact out.cells p (fun h => scratch p ⟨h, hit⟩) (fun h => result p ⟨h, hit⟩)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem FieldWorkspace.execute {k : FieldSite} {initial before : CPU} (w : FieldWorkspace k initial before) :
    FieldOutcome k initial before := by
  obtain ⟨words, ran, effect⟩ := w.run
  let e := k.call.entered before
  have entry : EnteredChild k.call initial.pc before e := k.call.enters w.site
  have shape := k.geometry w.site w.sp w.out w.pool w.even
  have result : (k.call.pointers before).1 = (k.result.region initial).base := by
    exact entry.destination.symm.trans (show e.reg 10 = _ from congrArg Region.base shape.result)
  have lhs : (k.call.pointers before).2.1 = (k.lhs.region initial).base := by
    exact entry.left.symm.trans (show e.reg 11 = _ from congrArg Region.base shape.lhs)
  have rhs : (k.call.pointers before).2.2 = (k.rhs.region initial).base := by
    exact entry.right.symm.trans (show e.reg 12 = _ from congrArg Region.base shape.rhs)
  have modulus : before.reg 27 = (multiplierConfig initial).base := w.pool
  refine ⟨ran, effect.pc, effect.stack, effect.output, effect.input, effect.modulus, effect.parity, ?_, ?_⟩
  · change (readLimbs (k.fieldAfter before).mem (k.result.region initial).base).value = _
    rw [show (k.fieldAfter before).mem = _ from effect.memory, result, read_written]
    simpa only [FieldSlot.contents, modulus, w.modulus, lhs, rhs] using effect.value
  · intro p scratch dest
    rw [show (k.fieldAfter before).mem = _ from effect.memory, result]
    have resources := w.resources
    have valid := resources.result.extent
    rw [shape.result] at valid
    have size : (k.result.region initial).bytes = 32 := by cases k <;> rfl
    rw [read_limbs_outside _ _ valid size _ _ dest]
    cases kind : k.op with
    | add => exact congrArg (fun m : Arm64.Memory => m.cells p) entry.memory
    | sub => exact congrArg (fun m : Arm64.Memory => m.cells p) entry.memory
    | mul =>
      have owned := (resources.multiply kind).2.2.1.stack
      have away : ¬(Crypto.P256.ModMul.RISCV64.stackRegion e).Contains p := by
        rw [shape.scratch]
        exact scratch
      change (Crypto.P256.ModMul.RISCV64.savedMemory e).cells p = before.mem.cells p
      have delta : 32 ≤ (p - Crypto.P256.ModMul.RISCV64.savedStack e).toNat :=
        outside_delta _ owned _ away
      rw [Crypto.P256.ModMul.RISCV64.saved_words, writeWords_outside _ _ _ 4 _ delta, entry.memory]

end Discv5.Imported.Secp256k1LiftX.RISCV64
