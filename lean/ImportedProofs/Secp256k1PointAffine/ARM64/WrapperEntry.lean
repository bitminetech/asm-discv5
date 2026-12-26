import ImportedProofs.Secp256k1PointAffine.ARM64.EntryMemory
import ImportedProofs.Secp256k1PointAffine.ARM64.PrefixValue

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside stackRegion_valid
  stackRegion_slice stackRegion_aligned regionSlices_disjoint disjoint_subsets readGrant_slice writeGrant_slice)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow)

def callStack (s : Arm64.State) : Region := stackRegion s.sp 320
def callOutput (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 64⟩
def callInput (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 96⟩
def callImage (s : Arm64.State) : Region := ⟨s.pc, 0x738⟩
def fieldRecord (s : Arm64.State) : Region := regionSlice (callImage s) modulusOffset 72
def exponentRecord (s : Arm64.State) : Region := regionSlice (callImage s) exponentOffset 32

def scope (s : Arm64.State) : BorrowScope where
  shared p := (callInput s).Contains p ∨ (callImage s).Contains p
  exclusive p := (callStack s).Contains p ∨ (callOutput s).Contains p

structure WrapperEntry (s : Arm64.State) : Prop where
  live : s.status = .Running
  wrapper : (affineImage s.pc).CodeLoaded s.mem
  power : (images s.pc .exponentiate).CodeLoaded s.mem
  multiplier : (images s.pc .multiply).CodeLoaded s.mem
  codeValid : (callImage s).Valid
  stack : Writable s.mem (callStack s)
  point : Readable s.mem (callInput s)
  output : Writable s.mem (callOutput s)
  field : Readable s.mem (fieldRecord s)
  exponent : Readable s.mem (exponentRecord s)
  stackSize : 320 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  xyAligned : (s.readReg64 .x0).toNat % 8 = 0
  pointAligned : (s.readReg64 .x1).toNat % 8 = 0
  baseAligned : s.pc.toNat % 8 = 0
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  stackPoint : (callStack s).Disjoint (callInput s)
  stackOutput : (callStack s).Disjoint (callOutput s)
  stackCode : (callStack s).Disjoint (callImage s)
  outputPoint : (callOutput s).Disjoint (callInput s)
  outputCode : (callOutput s).Disjoint (callImage s)
  fieldValue : (readLimbs s.mem (fieldRecord s).base).value = prime
  n0Value : (s.mem.read64 ((fieldRecord s).base + 32#64)).toNat = 0xd838091dd2253531
  montOne : (readLimbs s.mem ((fieldRecord s).base + 40#64)).value = 0x1000003d1
  exponentValue : (readLimbs s.mem (exponentRecord s).base).value = inverseExponent
  xReduced : (readLimbs s.mem (callInput s).base).value < prime
  yReduced : (readLimbs s.mem ((callInput s).base + 32#64)).value < prime
  zReduced : (readLimbs s.mem ((callInput s).base + 64#64)).value < prime

theorem save_slice (s : Arm64.State) :
    saveRegion s = regionSlice (callStack s) 224 96 := by
  unfold callStack
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem one_slice (s : Arm64.State) :
    oneRegion s = regionSlice (callStack s) 192 32 := by
  unfold callStack
  rw [stackRegion_slice _ _ _ _ (by decide)]
  unfold oneRegion oneAddress localStack
  change (⟨s.sp - 160#64 + 32#64, 32⟩ : Region) = ⟨s.sp - 128#64, 32⟩
  congr 1
  bv_omega

theorem WrapperEntry.entryGrants {s : Arm64.State} (h : WrapperEntry s) : EntryGrants s := by
  have savedValid : (saveRegion s).Valid := by
    rw [save_slice s]
    exact regionSlice_valid _ _ _ h.stack.toReadable.valid (by change _ ≤ 320; decide)
  have oneValid : (oneRegion s).Valid := by
    rw [one_slice s]
    exact regionSlice_valid _ _ _ h.stack.toReadable.valid (by change _ ≤ 320; decide)
  have savedWrite : ∀ p, (saveRegion s).Contains p → s.mem.canWrite p 1 = true := by
    rw [save_slice s]
    exact writeGrant_slice _ _ _ _ h.stack.toReadable.valid (by change _ ≤ 320; decide) h.stack.writes
  have oneWrite : ∀ p, (oneRegion s).Contains p → s.mem.canWrite p 1 = true := by
    rw [one_slice s]
    exact writeGrant_slice _ _ _ _ h.stack.toReadable.valid (by change _ ≤ 320; decide) h.stack.writes
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact beq_iff_eq.mpr (mask_aligned _ h.stackAligned)
  · exact mask_aligned _ (stackRegion_aligned s.sp 96 h.stackAligned (by decide) (by have := h.stackSize; omega))
  · intro i
    exact caller_region_write _ _ savedValid savedWrite (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96; omega)
  · intro i
    exact caller_region_write _ _ oneValid oneWrite (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 32; omega)

end Discv5.Imported.Secp256k1PointAffine.ARM64
