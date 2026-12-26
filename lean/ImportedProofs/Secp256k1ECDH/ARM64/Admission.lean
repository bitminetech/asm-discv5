import ImportedProofs.Secp256k1ECDH.ARM64.Entry

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Word)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

attribute [local irreducible] runDecoded
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned
  regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint readGrant_slice writeGrant_slice)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


def stack (s : State) : Region := stackRegion s.sp 1312
def input (s : State) : Region := ⟨s.readReg64 .x0, 33⟩
def secret (s : State) : Region := ⟨s.readReg64 .x1, 32⟩
def output (s : State) : Region := ⟨s.readReg64 .x2, 33⟩
def linked (s : State) : Region := ⟨s.pc, 0x1ac8⟩

abbrev LiftImage (s : State) := Secp256k1LiftX.ARM64.linkedRegion (s.pc + 0xa10#64)
abbrev LiftSlot := Secp256k1LiftX.ARM64.LimbSlot

open Secp256k1LiftX (prime sqrtExponent)
open Crypto.P256.ModPow (encodeMont)

structure Entry (s : State) : Prop where
  live : s.status = .Running
  code : ∀ routine, (images s.pc routine).CodeLoaded s.mem
  stackSize : 1312 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  codeAlignment : s.pc.toNat % 8 = 0
  stackGrant : Writable s.mem (stack s)
  secretGrant : Readable s.mem (secret s)
  stackSecret : (stack s).Disjoint (secret s)
  outputSecret : (output s).Disjoint (secret s)
  inputGrant : Readable s.mem (input s)
  outputGrant : Writable s.mem (output s)
  imageGrant : Readable s.mem (linked s)
  stackInput : (stack s).Disjoint (input s)
  stackOutput : (stack s).Disjoint (output s)
  stackCode : (stack s).Disjoint (linked s)
  outputInput : (output s).Disjoint (input s)
  outputCode : (output s).Disjoint (linked s)
  modulus : (readLimbs s.mem ((LiftImage s).base + 0xf28#64)).value = prime
  inverse : s.mem.read64 ((LiftImage s).base + 0xf48#64) = 0xd838091dd2253531#64
  one : (readLimbs s.mem ((LiftImage s).base + 0xf50#64)).value = encodeMont prime 1
  r2 : (readLimbs s.mem ((LiftImage s).base + 0xf70#64)).value = 0x1000007a2000e90a1
  seven : (readLimbs s.mem ((LiftImage s).base + 0x1058#64)).value = 0x700001ab7
  exponent : (readLimbs s.mem ((LiftImage s).base + 0x1098#64)).value = sqrtExponent

theorem lift_image (s : State) : LiftImage s = regionSlice (linked s) 0xa10 0x10b8 := rfl

theorem Entry.saveAccess {s : State} (h : Entry s) : Secp256k1LiftX.ARM64.SaveAccess s := by
  have save : stackRegion s.sp 96 = regionSlice (stack s) 1216 96 := by
    exact (stackRegion_slice s.sp 1312 1216 96 (by decide)).symm
  have frame := stackRegion_aligned s.sp 96 h.stackAligned (by decide) (by have := h.stackSize; omega)
  refine ⟨beq_iff_eq.mpr (mask_aligned _ h.stackAligned), mask_aligned _ frame, ?_⟩
  intro i
  have region := stackRegion_valid s.sp 96 (by have := h.stackSize; omega)
  exact caller_region_write s.mem (stackRegion s.sp 96) region (fun p ph =>
    h.stackGrant.writes p (regionSlice_inside _ 1216 96 h.stackGrant.toReadable.valid (by change 1216 + 96 ≤ 1312; decide) p (save ▸ ph)))
    (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

theorem Entry.liftRegisters {s : State} (h : Entry s) : LiftArguments s (liftState s) :=
  (lift_prefix (h.code .wrapper) h.live h.saveAccess.aligned h.saveAccess.frameAligned h.saveAccess.saved).1

theorem Entry.liftReplay {s : State} (h : Entry s) :
    LinkedExecution (images s.pc) s
      (decodedEvents openFrame s ++ [instructionObservation liftBranch (liftSite s)]) (liftState s) :=
  (lift_prefix (h.code .wrapper) h.live h.saveAccess.aligned h.saveAccess.frameAligned h.saveAccess.saved).2

end Discv5.Imported.Secp256k1ECDH.ARM64
