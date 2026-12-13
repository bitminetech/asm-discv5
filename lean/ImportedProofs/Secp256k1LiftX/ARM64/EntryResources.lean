import ImportedProofs.Secp256k1LiftX.ARM64.StartBody
import ImportedProofs.Secp256k1LiftX.ARM64.FieldResources

namespace Discv5.Imported.Secp256k1LiftX.ARM64

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.ARM64 (cells_preserved)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)

structure LiftEntry (s : State) : Prop where
  entryGeometry : PrefixGeometry s
  code : ∀ routine, (images s.pc routine).CodeLoaded s.mem
  image : Readable s.mem (linkedRegion s.pc)
  points : Writable s.mem (outputRegion s)
  stackImage : (frameRegion s).Disjoint (linkedRegion s.pc)
  pointImage : (outputRegion s).Disjoint (linkedRegion s.pc)
  stackPoint : (frameRegion s).Disjoint (outputRegion s)
  imageAlignment : s.pc.toNat % 8 = 0
  modulus : (LimbSlot.prime.contents s s).value = prime
  inverse : s.mem.read64 ((LimbSlot.prime.region s).base + 32#64) = 0xd838091dd2253531#64
  one : (LimbSlot.montgomeryOne.contents s s).value = encodeMont prime 1
  r2 : (LimbSlot.montgomeryR2.contents s s).value = 0x1000007a2000e90a1
  seven : (LimbSlot.montgomerySeven.contents s s).value = 0x700001ab7
  exponent : (LimbSlot.exponent.contents s s).value = sqrtExponent

theorem LiftEntry.modulusResources {s : State} (c : LiftEntry s) : ModulusGeometry s := by
  have valid : (modulusRegion s).Valid :=
    regionSlice_valid _ modulusOffset 32 c.image.valid (by change _ ≤ exponentOffset + 32; decide)
  have member (p : Word) (inside : (modulusRegion s).Contains p) :
      (linkedRegion s.pc).Contains p :=
    regionSlice_inside _ modulusOffset 32 c.image.valid (by change _ ≤ exponentOffset + 32; decide) p inside
  exact ⟨valid, fun p hit => c.stackImage p ⟨hit.1, member p hit.2⟩,
    fun p hit => c.image.bytes p (member p hit), c.modulus⟩

private theorem rawBase (s : State) :
    (LimbSlot.rawX.region s).base = s.sp - 288#64 := by
  exact congrArg Region.base (stackRegion_slice s.sp 448 160 32 (by decide))

theorem LiftEntry.start_keeps_outside_frame {s : State} (c : LiftEntry s) (opened : BodyStarted s)
    (p : Word) (outside : ¬ (frameRegion s).Contains p) :
    (readyToEncode s).mem.cells p = s.mem.cells p := by
  have frameValid := stackRegion_valid s.sp 448 c.entryGeometry.stackSize
  have data := opened.memory
  rw [← rawBase] at data
  rw [data]
  refine (cells_preserved _ (LimbSlot.rawX.region s) _ _ (by decide : 32 ≤ 32)
    (regionSlice_valid _ 160 32 frameValid (by change _ ≤ 448; decide)) ?_).trans
    (reads_saved_byte s p ?_)
  · intro hit
    exact outside (regionSlice_inside _ 160 32 frameValid (by change _ ≤ 448; decide) p hit)
  · apply caller_outside_delta (savedRegion s) c.entryGeometry.savedValid p
    exact fun hit => outside (c.entryGeometry.savedInside p hit)

theorem LiftEntry.start_keeps_image {s : State} (c : LiftEntry s) (opened : BodyStarted s)
    (p : Word) (inside : (linkedRegion s.pc).Contains p) :
    (readyToEncode s).mem.cells p = s.mem.cells p :=
  c.start_keeps_outside_frame opened p (fun hit => c.stackImage p ⟨hit, inside⟩)

theorem LiftEntry.started {s : State} (c : LiftEntry s) (opened : BodyStarted s) :
    FieldResources s (readyToEncode s) := by
  have kept := c.start_keeps_image opened
  have frameValid := stackRegion_valid s.sp 448 c.entryGeometry.stackSize
  have codeReads (p : Word) (w : Nat) (grant : s.mem.canRead p w = true) :
      (readyToEncode s).mem.canRead p w = true := by
    rw [opened.memory]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ grant)
  have writes (p : Word) (grant : s.mem.canWrite p 1 = true) :
      (readyToEncode s).mem.canWrite p 1 = true := by
    rw [opened.memory]
    exact (writeWords_canWrite _ _ _ _ _ _).trans ((writeWords_canWrite _ _ _ _ _ _).trans grant)
  refine ⟨⟨opened.sp, opened.output, opened.modulus⟩,
    ⟨⟨frameValid, fun p hit => codeReads p 1 (c.entryGeometry.stackRead p hit)⟩,
      fun p hit => writes p (c.entryGeometry.stackWrite p hit)⟩,
    ⟨⟨c.points.toReadable.valid, fun p hit => codeReads p 1 (c.points.toReadable.bytes p hit)⟩,
      fun p hit => writes p (c.points.writes p hit)⟩,
    ⟨c.image.valid, fun p hit => codeReads p 1 (c.image.bytes p hit)⟩,
    c.stackImage, c.pointImage, ?_, ?_⟩
  · have word := read_limbs_on c.image.valid kept modulusOffset
      (by change _ ≤ exponentOffset + 32; decide)
    change (LimbSlot.prime.contents s (readyToEncode s)).value = _
    rw [LimbSlot.contents, show (LimbSlot.prime.region s).base =
      (linkedRegion s.pc).base + BitVec.ofNat 64 modulusOffset from rfl, word]
    exact c.modulus
  · have word := read_word_on c.image.valid kept (modulusOffset + 32)
      (by change _ ≤ exponentOffset + 32; decide)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at word
    exact word.trans c.inverse

theorem LiftEntry.started_raw {s : State} (opened : BodyStarted s) :
    LimbSlot.rawX.contents s (readyToEncode s) =
      Crypto.Kzg.FrFromDigest.digestWords s.mem (s.readReg64 .x1 + 1#64) := by
  rw [LimbSlot.contents, rawBase, ← opened.sp]
  exact opened.x

theorem LiftEntry.started_constant {s : State} (c : LiftEntry s) (opened : BodyStarted s)
    (offset : Nat) (fits : offset + 32 ≤ exponentOffset + 32) :
    readLimbs (readyToEncode s).mem (s.pc + BitVec.ofNat 64 offset) =
      readLimbs s.mem (s.pc + BitVec.ofNat 64 offset) :=
  read_limbs_on c.image.valid (c.start_keeps_image opened) offset fits

end Discv5.Imported.Secp256k1LiftX.ARM64
