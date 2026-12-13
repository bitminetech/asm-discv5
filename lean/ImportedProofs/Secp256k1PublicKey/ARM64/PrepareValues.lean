import ImportedProofs.Secp256k1PublicKey.ARM64.PrepareEntry

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (Memory State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.P256.ModPow.ARM64 (limbs_written limbs_preserved cells_preserved)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Secp256k1PointAdd.ARM64 (Readable Writable)

abbrev block (addr : Addr) : Region := ⟨addr, 32⟩

theorem other_block (m : Memory) (dst src : Addr) (value : Words)
    (dv : (block dst).Valid) (sv : (block src).Valid)
    (apart : (block dst).Disjoint (block src)) :
    readLimbs (writeLimbs m dst value) src = readLimbs m src := by
  simpa only [BitVec.add_zero] using
    limbs_preserved m (block dst) (block src) value 0 (by decide : 32 ≤ 32)
      (by decide : 0 + 32 ≤ 32) dv sv apart

def localBlocks (s : State) (m : Memory) : Words × Words × Words × Words :=
  (readLimbs m s.sp, readLimbs m (s.sp + 32#64), readLimbs m (s.sp + 64#64),
    readLimbs m (s.sp + 96#64))

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8500000 in
theorem PrepareEffects.localValues {s : State} (h : PrepareEffects s)
    (localValid : (⟨s.sp, 384⟩ : Region).Valid)
    (poolX : (block (s.pc + 0x1ba4#64)).Valid)
    (poolY : (block (s.pc + 0x1bc4#64)).Valid)
    (poolZ : (block (s.pc + 0x1afc#64)).Valid)
    (apartX : (⟨s.sp, 384⟩ : Region).Disjoint (block (s.pc + 0x1ba4#64)))
    (apartY : (⟨s.sp, 384⟩ : Region).Disjoint (block (s.pc + 0x1bc4#64)))
    (apartZ : (⟨s.sp, 384⟩ : Region).Disjoint (block (s.pc + 0x1afc#64))) :
    localBlocks s (runDecoded prepareMul s).mem =
      (limbs s, readLimbs s.mem (s.pc + 0x1ba4#64), readLimbs s.mem (s.pc + 0x1bc4#64),
        readLimbs s.mem (s.pc + 0x1afc#64)) := by
  let r : Region := ⟨s.sp, 384⟩
  have val (o : Nat) (fit : o + 32 ≤ 384) : (block (s.sp + BitVec.ofNat 64 o)).Valid :=
    regionSlice_valid r o 32 localValid fit
  have ext (o : Nat) (fit : o + 32 ≤ 384) (p : Addr)
      (away : r.Disjoint (block p)) : (block (s.sp + BitVec.ofNat 64 o)).Disjoint (block p) :=
    fun a mem => away a ⟨regionSlice_inside r o 32 localValid fit a mem.1, mem.2⟩
  have apart (i j : Nat) (hi : i + 32 ≤ 384) (hj : j + 32 ≤ 384) (nonoverlap : i + 32 ≤ j ∨ j + 32 ≤ i) :
      (block (s.sp + BitVec.ofNat 64 i)).Disjoint (block (s.sp + BitVec.ofNat 64 j)) :=
    Secp256k1PointAdd.ARM64.slice_apart localValid hi hj nonoverlap
  have zeroVal : (block s.sp).Valid := by simpa using val 0 (by decide)
  have zeroExt (p : Addr) (away : r.Disjoint (block p)) : (block s.sp).Disjoint (block p) := by
    simpa using ext 0 (by decide) p away
  let x := s.pc + 0x1ba4#64
  let y := s.pc + 0x1bc4#64
  let z := s.pc + 0x1afc#64
  have captureX : readLimbs (prepareX s).mem x = readLimbs s.mem x := by
    rw [h.capture, other_block _ _ _ _ zeroVal poolX (zeroExt x apartX)]
  have copyY : readLimbs (prepareY s).mem y = readLimbs s.mem y := by
    rw [h.x, other_block _ _ _ _ (val 32 (by decide)) poolY (ext 32 (by decide) y apartY),
      h.capture, other_block _ _ _ _ zeroVal poolY (zeroExt y apartY)]
  have copyZ : readLimbs (prepareZ s).mem z = readLimbs s.mem z := by
    rw [h.y, other_block _ _ _ _ (val 64 (by decide)) poolZ (ext 64 (by decide) z apartZ),
      h.x, other_block _ _ _ _ (val 32 (by decide)) poolZ (ext 32 (by decide) z apartZ),
      h.capture, other_block _ _ _ _ zeroVal poolZ (zeroExt z apartZ)]
  have keep (m : Memory) (w : Words) (i j : Nat) (hi : i + 32 ≤ 384) (hj : j + 32 ≤ 384)
      (separated : i + 32 ≤ j ∨ j + 32 ≤ i) :
      readLimbs (writeLimbs m (s.sp + BitVec.ofNat 64 i) w) (s.sp + BitVec.ofNat 64 j) =
        readLimbs m (s.sp + BitVec.ofNat 64 j) :=
    other_block _ _ _ _ (val i hi) (val j hj) (apart i j hi hj separated)
  have keepScalar (m : Memory) (w : Words) (i : Nat) (hi : i + 32 ≤ 384) (away : 32 ≤ i) :
      readLimbs (writeLimbs m (s.sp + BitVec.ofNat 64 i) w) s.sp = readLimbs m s.sp := by
    simpa using keep m w i 0 hi (by decide) (Or.inr away)
  unfold localBlocks
  apply Prod.ext
  · rw [h.z, keepScalar _ _ 96 (by decide) (by decide), h.y,
      keepScalar _ _ 64 (by decide) (by decide), h.x, keepScalar _ _ 32 (by decide) (by decide),
      h.capture, limbs_written]
  · apply Prod.ext
    · rw [h.z, keep _ _ 96 32 (by decide) (by decide) (by decide), h.y,
        keep _ _ 64 32 (by decide) (by decide) (by decide), h.x, limbs_written]
      exact captureX
    · apply Prod.ext
      · rw [h.z, keep _ _ 96 64 (by decide) (by decide) (by decide), h.y, limbs_written]
        exact copyY
      · rw [h.z, limbs_written]
        exact copyZ

theorem PrepareEffects.frame_within {s : State} (h : PrepareEffects s) (size : Nat) (bound : 128 ≤ size)
    (valid : (⟨s.sp, size⟩ : Region).Valid) (p : Addr)
    (outside : ¬ (⟨s.sp, size⟩ : Region).Contains p) :
    (runDecoded prepareMul s).mem.cells p = s.mem.cells p := by
  let r : Region := ⟨s.sp, size⟩
  have keep (m : Memory) (w : Words) (offset : Nat) (fit : offset + 32 ≤ size) :
      (writeLimbs m (s.sp + BitVec.ofNat 64 offset) w).cells p = m.cells p :=
    cells_preserved m (regionSlice r offset 32) w p (by rfl)
      (regionSlice_valid r offset 32 valid fit)
      (fun inside => outside (regionSlice_inside r offset 32 valid fit p inside))
  rw [h.z, keep _ _ 96 (by omega), h.y, keep _ _ 64 (by omega), h.x, keep _ _ 32 (by omega), h.capture]
  simpa using keep _ _ 0 (by omega)

theorem PrepareEffects.frame {s : State} (h : PrepareEffects s)
    (valid : (⟨s.sp, 384⟩ : Region).Valid) (p : Addr)
    (outside : ¬ (⟨s.sp, 384⟩ : Region).Contains p) :
    (runDecoded prepareMul s).mem.cells p = s.mem.cells p :=
  h.frame_within 384 (by decide) valid p outside

theorem PrepareEffects.readable {s : State} (h : PrepareEffects s) (r : Region)
    (read : Readable r s.mem) : Readable r (runDecoded prepareMul s).mem := by
  intro p inside
  rw [h.z, h.y, h.x, h.capture]
  iterate 4
    apply Crypto.HMACSHA256.ARM64.writeWords_canRead
  exact read p inside

theorem PrepareEffects.writable {s : State} (h : PrepareEffects s) (r : Region)
    (write : Writable r s.mem) : Writable r (runDecoded prepareMul s).mem := by
  intro p inside
  rw [h.z, h.y, h.x, h.capture]
  simpa only [writeLimbs, Crypto.HMACSHA256.ARM64.writeWords_canWrite] using write p inside

end Discv5.Imported.Secp256k1PublicKey.ARM64
