import ImportedProofs.Secp256k1PublicKey.ARM64.MulInput
import ImportedProofs.Secp256k1PublicKey.ARM64.MulAdmission
import ImportedProofs.Secp256k1PointMul.ARM64.ChildGeometry

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (codeLoaded_iff)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned regionSlice
  regionSlice_valid regionSlice_inside disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.ModPow.ARM64 (mask_aligned)
open Secp256k1PointAdd.ARM64 (Readable Writable)
open Secp256k1PointMul.ARM64 (ValueAt image_base image_bytes)
open Secp256k1PointDouble (prime)

abbrev Mul := Secp256k1PointMul.ARM64.Image

structure MulPool (base : Addr) (s : State) : Prop where
  modulusValid : (Secp256k1PointMul.ARM64.modulus (mulBase base)).Valid
  b3Valid : (Secp256k1PointMul.ARM64.b3 (mulBase base)).Valid
  modulusAligned : (Secp256k1PointMul.ARM64.modulus (mulBase base)).base.toNat % 8 = 0
  b3Aligned : (Secp256k1PointMul.ARM64.b3 (mulBase base)).base.toNat % 8 = 0
  modulusRead : Readable (Secp256k1PointMul.ARM64.modulus (mulBase base)) s.mem
  b3Read : Readable (Secp256k1PointMul.ARM64.b3 (mulBase base)) s.mem
  modulusAway : (completeStack s).Disjoint (Secp256k1PointMul.ARM64.modulus (mulBase base))
  b3Away : (completeStack s).Disjoint (Secp256k1PointMul.ARM64.b3 (mulBase base))
  modulusValue : ValueAt s.mem (Secp256k1PointMul.ARM64.modulus (mulBase base)).base = prime
  inverseValue : s.mem.read64 ((Secp256k1PointMul.ARM64.modulus (mulBase base)).base + 32) =
    0xd838091dd2253531
  oneValue : ValueAt s.mem ((Secp256k1PointMul.ARM64.modulus (mulBase base)).base + 40) = 0x1000003d1
  b3Value : ValueAt s.mem (Secp256k1PointMul.ARM64.b3 (mulBase base)).base = 0x1500005025

structure PreparedEntry (base : Addr) (s : State) : Prop where
  available : 1312 ≤ s.sp.toNat
  stackRead : Readable (completeStack s) s.mem
  stackWrite : Writable (completeStack s) s.mem
  loadedImages : ImagesLoaded base s.mem
  textAway : ∀ i : Image, (completeStack s).Disjoint (text (images base i))
  preparation : PrepareEntry base s
  generatorPool : GeneratorPool base s
  mulPool : MulPool base s

theorem PreparedEntry.localInside {base : Addr} {s : State} (h : PreparedEntry base s) :
    ∀ p, (localFrame s).Contains p → (completeStack s).Contains p := by
  rw [localFrameSlice]
  exact regionSlice_inside _ 928 384 (stackRegion_valid _ _ h.available) (by change 1312 ≤ 1312; decide)

theorem PreparedEntry.spillInside {base : Addr} {s : State} (h : PreparedEntry base s) :
    ∀ p, (spills s).Contains p → (completeStack s).Contains p := by
  rw [preservedSpillsSlice]
  exact regionSlice_inside _ 1216 96 (stackRegion_valid _ _ h.available) (by change 1312 ≤ 1312; decide)

theorem PreparedEntry.codeKept {base : Addr} {s t : State} (entry : EntryMemory base s)
    (h : PreparedEntry base s) (d : Dispatched base s t) (effect : PrepareEffects t) (i : Image) :
    (images base i).CodeLoaded (runDecoded prepareMul t).mem := by
  apply KeepsRegion.loaded _ (h.loadedImages i)
  exact prepare_keeps_region entry d effect _ (disjoint_subsets (h.textAway i) h.localInside (fun _ hp => hp))
    (disjoint_subsets (h.textAway i) h.spillInside (fun _ hp => hp))

theorem prepare_read {base : Addr} {s t : State} (d : Dispatched base s t)
    (h : PrepareEffects t) {p : Addr} (grant : s.mem.canRead p 1 = true) :
    (runDecoded prepareMul t).mem.canRead p 1 = true := by
  rw [h.z, h.y, h.x, h.capture, d.memory]
  apply writeWords_canRead _ _ _ 4
  apply writeWords_canRead _ _ _ 4
  apply writeWords_canRead _ _ _ 4
  apply writeWords_canRead _ _ _ 4
  exact writeWords_canRead _ _ _ 12 _ _ grant

theorem prepare_write {base : Addr} {s t : State} (d : Dispatched base s t)
    (h : PrepareEffects t) (p : Addr) :
    (runDecoded prepareMul t).mem.canWrite p 1 = s.mem.canWrite p 1 := by
  rw [h.z, h.y, h.x, h.capture, d.memory]
  simp only [writeLimbs, frameMem, writeWords_canWrite]

end Discv5.Imported.Secp256k1PublicKey.ARM64
