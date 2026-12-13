import ImportedProofs.Secp256k1LiftX.ARM64.Admission
import ImportedProofs.Secp256k1LiftX.ARM64.LocalStores

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.HMACSHA256 (regionSlice stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem writeWords_canWrite)
open Crypto.P256.ModPow.ARM64 (writable_block limbs_written)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.Kzg.FrFromDigest (digestWords)

def readyToEncode (s : Arm64.State) :=
  runDecoded (LocalStore.coordinate.setup) (afterCoordinate s)

structure BodyStarted (s : Arm64.State) : Prop where
  pc : (readyToEncode s).pc = s.pc + BitVec.ofNat 64 (Call.encodeX.offset - 16)
  sp : (readyToEncode s).sp = s.sp - 288#64
  x : readLimbs (readyToEncode s).mem (readyToEncode s).sp =
      Crypto.Kzg.FrFromDigest.digestWords s.mem (s.readReg64 .x1 + 1#64)
  memory : (readyToEncode s).mem = writeLimbs (frameMem s 96#64) (s.sp - 288#64)
    (Crypto.Kzg.FrFromDigest.digestWords s.mem (s.readReg64 .x1 + 1#64))
  parity : (readyToEncode s).readReg64 .x21 = (s.mem.read8 (s.readReg64 .x1)).setWidth 64
  output : (readyToEncode s).readReg64 .x19 = s.readReg64 .x0
  modulus : (readyToEncode s).readReg64 .x28 = (modulusRegion s).base
  status : (readyToEncode s).status = .Running
  trace : LinkedExecution (images s.pc) s
    (decodedEvents Block.tag.ops s ++ decodedEvents Block.coordinate.ops (afterTag s) ++
      decodedEvents LocalStore.coordinate.setup (afterCoordinate s))
    (readyToEncode s)

theorem start_body {s : Arm64.State} (c : PrefixGeometry s) (m : ModulusGeometry s)
    (tag : s.mem.read8 (s.readReg64 .x1) = 2#8 ∨ s.mem.read8 (s.readReg64 .x1) = 3#8)
    (validX : (Crypto.Kzg.FrFromDigest.digestWords s.mem (s.readReg64 .x1 + 1#64)).value < prime) :
    BodyStarted s := by
  obtain ⟨mods, modValue⟩ := m.rangeResources c
  have tagView := tag_outcome s c.prefix
  have coord : CoordinateDecision (afterTag s) (afterCoordinate s) :=
    coordinate_decision _ c.coordinateGrant mods
  have accepted : (Crypto.Kzg.FrFromDigest.digestWords (afterTag s).mem
      ((afterTag s).readReg64 .x20 + 1#64)).value <
      (Crypto.P256.PointLoad.ARM64.modulusWordsAt (coordinateRead (afterTag s))).value := by
    rwa [c.coordinateUnchanged, modValue]
  have tagPC : (afterTag s).pc = s.pc + 0x40#64 := by
    rw [tagView.pc, if_pos tag]
  have coordPC : (afterCoordinate s).pc =
      s.pc + BitVec.ofNat 64 LocalStore.coordinate.offset := by
    rw [coord.pc, tagPC, if_pos accepted, BitVec.add_assoc]
    rfl
  have sp := coord.stack.trans tagView.stack
  have live := coord.status.trans tagView.live
  have mem := coord.memory.trans tagView.memory
  have frameBase : (frameRegion s).base + BitVec.ofNat 64 160 = s.sp - 288#64 := by
    have win := congrArg Crypto.Baseline.Region.base
      (stackRegion_slice s.sp 448 160 32 (by decide))
    exact win
  have grants : Crypto.P256.ModAdd.ARM64.WriteBlock (afterCoordinate s).mem
      ((afterCoordinate s).sp + LocalStore.coordinate.slot) := by
    rw [mem, sp, LocalStore.slot, BitVec.add_zero, ← frameBase]
    exact writable_block _ _ 160 (stackRegion_valid _ _ c.stackSize)
      (fun p hp => (writeWords_canWrite _ _ _ _ _ _).trans (c.stackWrite p hp))
      (by change 160 + 32 ≤ 448; decide)
  have head := Block.tag.replay (images s.pc) .lift rfl (by simp [Block.extent]) c.loaded tagView.live
  have parse := Block.coordinate.replay (images s.pc) .lift rfl tagPC (head.keeps_code c.loaded) live
  obtain ⟨store, write, next⟩ :=
    LocalStore.coordinate.replay coordPC ((head.append parse).keeps_code c.loaded) live grants
  have xValue : limbs (afterCoordinate s) =
      Crypto.Kzg.FrFromDigest.digestWords s.mem (s.readReg64 .x1 + 1#64) :=
    coord.coordinate.trans c.coordinateUnchanged
  have tagKept : (afterCoordinate s).readReg64 .x21 = (afterTag s).readReg64 .x21 :=
    (decoded_register_frame nativeSaved Block.coordinate.ops (afterTag s) (by decide +kernel)).regs 21#5
      (by decide)
  refine ⟨next, write.sp.trans sp, ?_, ?_, write.parity.trans (tagKept.trans tagView.tag), write.output.trans (coord.output.trans tagView.output),
    write.modulus.trans (coord.modulus.trans tagView.modulus), write.status.trans live,
    (head.append parse).append store⟩
  · change readLimbs (runDecoded LocalStore.coordinate.setup (afterCoordinate s)).mem
        (runDecoded LocalStore.coordinate.setup (afterCoordinate s)).sp = _
    rw [write.memory, write.sp, LocalStore.slot, BitVec.add_zero, limbs_written]
    exact xValue
  · change (runDecoded LocalStore.coordinate.setup (afterCoordinate s)).mem = _
    rw [write.memory, mem, sp, LocalStore.slot, BitVec.add_zero]
    exact congrArg (writeLimbs (frameMem s 96#64) (s.sp - 288#64)) xValue

end Discv5.Imported.Secp256k1LiftX.ARM64
