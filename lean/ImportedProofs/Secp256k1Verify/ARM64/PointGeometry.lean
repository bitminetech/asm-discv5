import ImportedProofs.Secp256k1Verify.ARM64.PrepareConstants
import ImportedProofs.Secp256k1Verify.ARM64.PointCalls
import ImportedProofs.Secp256k1Verify.ARM64.ScopedReplay

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.ARM64.Linked (LinkedExecution)
open Discv5.MessageDecrypt.ARM64 (viewMemory_readable viewMemory_writable viewMemory_code readable_materialized)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

namespace Mul
open Secp256k1PointMul.ARM64 (Image)

def codeOffset : Image → Nat
  | .wrapper => 0x500
  | .add .wrapper => 0x670
  | .double .wrapper => 0xa30
  | .add (.child o) | .double (.child o) =>
    match o with
    | .mul => 0xe20
    | .add => 0x1190
    | .sub => 0x11f0

def codeSize : Image → Nat
  | .wrapper => 364
  | .add .wrapper => 952
  | .double .wrapper => 580
  | .add (.child o) | .double (.child o) => 4 * Secp256k1PointAdd.ARM64.childSteps o

theorem extent (s : State) (i : Image) :
    Secp256k1PointMul.ARM64.codeRegion (s.pc + BitVec.ofNat 64 pointMulOffset) i =
      regionSlice (linked s) (codeOffset i) (codeSize i) := by
  cases i with
  | wrapper => rfl
  | add i =>
    cases i with
    | wrapper =>
      change (⟨s.pc + 0x500#64 + 0x170#64, 952⟩ : Region) = _
      rw [BitVec.add_assoc]
      rfl
    | child o =>
      cases o <;> simp only [Secp256k1PointMul.ARM64.codeRegion, Secp256k1PointMul.ARM64.addBase,
        Secp256k1PointAdd.ARM64.codeRegion, BitVec.add_assoc]
      all_goals rfl
  | double i =>
    cases i with
    | wrapper =>
      change (⟨s.pc + 0x500#64 + 0x530#64, 580⟩ : Region) = _
      rw [BitVec.add_assoc]
      rfl
    | child o =>
      cases o <;> simp only [Secp256k1PointMul.ARM64.codeRegion, Secp256k1PointMul.ARM64.doubleBase,
        Secp256k1PointDouble.ARM64.codeRegion, BitVec.add_assoc]
      all_goals rfl

theorem codeBegins (i : Image) : 0x500 ≤ codeOffset i := by
  cases i with
  | wrapper => decide
  | add i => cases i with | wrapper => decide | child o => cases o <;> decide
  | double i => cases i with | wrapper => decide | child o => cases o <;> decide

theorem codeEnds (i : Image) : codeOffset i + codeSize i ≤ 0x1418 := by
  cases i with
  | wrapper => decide
  | add i => cases i with | wrapper => decide | child o => cases o <;> decide
  | double i => cases i with | wrapper => decide | child o => cases o <;> decide

end Mul

theorem Entry.sliceCodeInside {s : State} (h : Entry s) (off len : Nat) (fit : off + len ≤ 0x1418) :
    ∀ p, (regionSlice (linked s) off len).Contains p → (linked s).Contains p :=
  regionSlice_inside _ _ _ h.imageGrant.valid fit

theorem Entry.sliceReturnOutside {s : State} (h : Entry s) (offset size ret : Nat)
    (before : ret + 1 ≤ offset) (fit : offset + size ≤ 0x1418) :
    ¬ (regionSlice (linked s) offset size).Contains (s.pc + BitVec.ofNat 64 ret) := by
  intro covered
  have valid := h.imageGrant.valid
  have small : ret + 1 ≤ 0x1418 := by omega
  have permit := regionSlice_valid (linked s) ret 1 valid small
  have atReturn := caller_region_contains_offset _ permit 0 (by change 0 < 1; decide)
  have address : (regionSlice (linked s) ret 1).base + BitVec.ofNat 64 0 =
      s.pc + BitVec.ofNat 64 ret := by rw [BitVec.add_zero]; rfl
  rw [address] at atReturn
  exact regionSlices_disjoint _ ret 1 offset size valid before fit _ ⟨atReturn, covered⟩

end Discv5.Imported.Secp256k1Verify.ARM64
