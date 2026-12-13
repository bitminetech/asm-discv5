import ImportedProofs.Secp256k1LiftX.RISCV64.FieldGeometry
import ImportedProofs.Secp256k1LiftX.Arithmetic
import ImportedProofs.Secp256k1PointAffine.RISCV64.MemoryGrants

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.P256.ModMul.RISCV64 (Footprints constantRegion leftRegion rightRegion)
open Crypto.P256.PointLoad.RISCV64 (fieldRead fieldRun)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.slice Writable.slice)

structure FieldWorkspace (k : FieldSite) (initial before : CPU) : Prop where
  site : before.pc = initial.pc + BitVec.ofNat 64 k.call.startOffset
  sp : before.reg 2 = initial.reg 2 - 304#64
  out : before.reg 9 = initial.reg 10
  pool : before.reg 27 = initial.pc + 0x1068#64
  even : initial.pc.toNat % 2 = 0
  ready : Grants initial.pc before
  exec : CodeGrants ((images initial.pc).bytes (fieldRoutine k.op))
    ((images initial.pc).address (fieldRoutine k.op)) before
  workRead : Readable before.mem (stackAt initial)
  workWrite : Writable before.mem (stackAt initial)
  outRead : Readable before.mem (FieldSlot.x.region initial)
  outWrite : Writable before.mem (FieldSlot.x.region initial)
  imageRead : Readable before.mem (imageAt initial)
  stackCode : (stackAt initial).Disjoint (imageAt initial)
  stackOutput : (stackAt initial).Disjoint (outputAt initial)
  outValid : (outputAt initial).Valid
  modulus : (readLimbs before.mem (multiplierConfig initial).base).value = prime
  inverse : (before.mem.read64 ((multiplierConfig initial).base + 32#64)).toNat = 0xd838091dd2253531
  lhs : (readLimbs before.mem (k.lhs.region initial).base).value < prime
  rhs : (readLimbs before.mem (k.rhs.region initial).base).value < prime

private theorem output_inside (initial : CPU) (valid : (outputAt initial).Valid) :
    ∀ p, (FieldSlot.x.region initial).Contains p → (outputAt initial).Contains p := by
  have same : FieldSlot.x.region initial = regionSlice (outputAt initial) 0 32 := by
    simp [FieldSlot.region, regionSlice, outputAt]
  rw [same]
  exact regionSlice_inside _ _ _ valid (by change 32 ≤ 96; decide)

private theorem scratch_separate {k : FieldSite} {initial before : CPU} (w : FieldWorkspace k initial before)
    (slot : FieldSlot)
    (admitted : match slot with
      | .work n => 208 ≤ n ∧ n + 32 ≤ 512
      | .image n => n + 32 ≤ 0x11f8
      | .x => True) :
    (multiplierScratch initial).Disjoint (slot.region initial) := by
  have scratch := regionSlice_inside (stackAt initial) 176 32 w.workRead.extent (by change 208 ≤ 512; decide)
  cases slot with
  | work n =>
    exact regionSlices_disjoint _ 176 32 n 32 w.workRead.extent admitted.1 admitted.2
  | image n =>
    exact disjoint_subsets w.stackCode scratch (regionSlice_inside _ n 32 w.imageRead.extent admitted)
  | x =>
    exact disjoint_subsets w.stackOutput scratch (output_inside initial w.outValid)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem FieldWorkspace.resources {k : FieldSite} {initial before : CPU} (w : FieldWorkspace k initial before) :
    FieldResources k.op (k.call.entered before) := by
  let e := k.call.entered before
  have entry : EnteredChild k.call initial.pc before e := k.call.enters w.site
  have g := k.geometry w.site w.sp w.out w.pool w.even
  have sr (n : Nat) (aligned : n % 8 = 0) (extent : n + 32 ≤ 512) :
      Readable before.mem (FieldSlot.work n |>.region initial) :=
    Discv5.Imported.Secp256k1PointAffine.RISCV64.Readable.slice w.workRead n 32 aligned extent
  have sw (n : Nat) (aligned : n % 8 = 0) (extent : n + 32 ≤ 512) :
      Writable before.mem (FieldSlot.work n |>.region initial) :=
    Discv5.Imported.Secp256k1PointAffine.RISCV64.Writable.slice w.workWrite n 32 aligned extent
  have ir (n : Nat) (aligned : n % 8 = 0) (extent : n + 32 ≤ 0x11f8) :
      Readable before.mem (FieldSlot.image n |>.region initial) :=
    Discv5.Imported.Secp256k1PointAffine.RISCV64.Readable.slice w.imageRead n 32 aligned extent
  have lhs : Readable e.mem (leftRegion e) := by
    rw [entry.memory, g.lhs]
    cases k <;> first | exact w.outRead | exact sr _ (by decide) (by decide)
  have rhs : Readable e.mem (rightRegion e) := by
    rw [entry.memory, g.rhs]
    cases k <;> first | exact w.outRead | exact sr _ (by decide) (by decide) | exact ir _ (by decide) (by decide)
  have cfg : Readable e.mem (constantRegion e) := by
    rw [entry.memory, g.config]
    exact Discv5.Imported.Secp256k1PointAffine.RISCV64.Readable.slice w.imageRead 0x1068 40
      (by decide) (by change 0x1068 + 40 ≤ 0x11f8; decide)
  have dest : Writable e.mem (Crypto.P256.ModMul.RISCV64.resultRegion e) := by
    rw [entry.memory, g.result]
    cases k <;> first | exact w.outWrite | exact sw _ (by decide) (by decide)
  have modulusValue : (fieldRead e 13).value = prime := by
    change (readLimbs e.mem (constantRegion e).base).value = prime
    rw [entry.memory, g.config]
    exact w.modulus
  have inverseValue : (e.mem.read64 (e.reg 13 + 32#64)).toNat = 0xd838091dd2253531 := by
    change (e.mem.read64 ((constantRegion e).base + 32#64)).toNat = _
    rw [entry.memory, g.config]
    exact w.inverse
  refine ⟨lhs, rhs, cfg, dest, ?_, ?_, g.link, fun _ => ?_⟩
  · rw [modulusValue]
    change (readLimbs e.mem (leftRegion e).base).value < prime
    rw [entry.memory, g.lhs]
    exact w.lhs
  · rw [modulusValue]
    change (readLimbs e.mem (rightRegion e).base).value < prime
    rw [entry.memory, g.rhs]
    exact w.rhs
  · have rd : Readable e.mem (Crypto.P256.ModMul.RISCV64.stackRegion e) := by
      rw [entry.memory, g.scratch]
      exact sr 176 (by decide) (by decide)
    have wr : Writable e.mem (Crypto.P256.ModMul.RISCV64.stackRegion e) := by
      rw [entry.memory, g.scratch]
      exact sw 176 (by decide) (by decide)
    refine ⟨rd, wr, ⟨rd.extent, dest.extent, lhs.extent, rhs.extent, cfg.extent, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [g.scratch, g.result]
      apply scratch_separate w
      cases k <;> simp only [FieldSite.result] <;> decide
    · rw [g.scratch, g.lhs]
      apply scratch_separate w
      cases k <;> simp only [FieldSite.lhs] <;> decide
    · rw [g.scratch, g.rhs]
      apply scratch_separate w
      cases k <;> simp only [FieldSite.rhs] <;> decide
    · rw [g.scratch, g.config]
      exact disjoint_subsets w.stackCode
        (regionSlice_inside _ 176 32 w.workRead.extent (by change 208 ≤ 512; decide))
        (regionSlice_inside _ 0x1068 40 w.imageRead.extent (by change 0x1068 + 40 ≤ 0x11f8; decide))
    · rw [modulusValue, inverseValue]
      exact modulus_inverse

theorem FieldWorkspace.run {k : FieldSite} {initial before : CPU} (w : FieldWorkspace k initial before) :
    ∃ words : Words, Replay (images initial.pc) before (k.call.fieldEvents k.op before)
      (fieldRun k.op (k.call.entered before)) ∧
      FieldStage k.call k.op initial.pc before (fieldRun k.op (k.call.entered before)) words :=
  k.call.field_from_resources k.op k.target w.site w.ready w.exec w.resources

end Discv5.Imported.Secp256k1LiftX.RISCV64
