import Proofs.Discv5IDVerifyRISCV64ThroughHash

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (HashReturn hashReference)
open Discv5.Imported.Secp256k1Verify.RISCV64 (stack linked source hash signature destination scope)

structure VerifierArguments (linked : LinkLayout) (initial hashed child : CPU) : Prop where
  ip : child.pc = linkedAddress linked + Edge.verify.targetOffset linked
  returnPC : child.reg 1 = linkedAddress linked + 0x74#64
  stackPtr : child.reg 2 = frameSP initial
  keyPtr : child.reg 10 = initial.reg 10
  digestPtr : child.reg 11 = frameSP initial + 272#64
  signaturePtr : child.reg 12 = initial.reg 12 + 96#64
  outputPtr : child.reg 13 = initial.reg 14
  mem : child.mem = hashed.mem

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem verifier_arguments_after_hash {linked : LinkLayout}
    {initial domain challenge ephemeral before hashed : CPU}
    (copies : CopySequence initial domain challenge ephemeral before)
    (returned : HashReturn (hashEntry linked (Edge.digest.prepare before)) hashed
      (hashReference (hashEntry linked (Edge.digest.prepare before))))
    (loaded : hashed.pc = linkedAddress linked + 0x66#64) :
    VerifierArguments linked initial hashed (verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)) := by
  let ready := Edge.verify.prepare hashed
  let child := verifierEntry linked (linkedAddress linked) ready
  obtain ⟨key, sp, header, output⟩ := restored_verifier_arguments copies returned
  have regs := (Edge.verify.arguments_effect hashed).1
  have pc : hashed.pc = linkedAddress linked + BitVec.ofNat 64 Edge.verify.setupOffset := loaded
  have callPC := Edge.verify.prepared_pc linked (linkedAddress linked) hashed pc
  change ready.pc = _ at callPC
  have callOffset : BitVec.ofNat 64 (Edge.verify.site linked).offset = 0x70#64 := by cases linked <;> rfl
  rw [callOffset] at callPC
  have argKey : ready.reg 10 = hashed.reg 9 := congrArg Prod.fst regs
  have argDigest : ready.reg 11 = hashed.reg 2 + 272#64 := congrArg (fun p => p.2.1) regs
  have argSignature : ready.reg 12 = hashed.reg 18 + 96#64 := congrArg (fun p => p.2.2.1) regs
  have argOutput : ready.reg 13 = hashed.reg 22 := congrArg (fun p => p.2.2.2) regs
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (ready.put 1 (ready.advance 4).pc).reg 1 = _
    simp only [CPU.put, CPU.reg, CPU.advance, Vector.getElem_set_self, callPC, BitVec.add_assoc]
    rfl
  · exact (Edge.verify.entry_preserves_register linked (linkedAddress linked) hashed 2
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans sp
  · change (ready.put 1 (ready.advance 4).pc).reg 10 = _
    simpa (config := {decide := true}) only [CPU.put, CPU.reg, Vector.getElem_set_ne] using argKey.trans key
  · change (ready.put 1 (ready.advance 4).pc).reg 11 = _
    simpa (config := {decide := true}) only [CPU.put, CPU.reg, Vector.getElem_set_ne] using
      argDigest.trans (congrArg (fun sp => sp + 272#64) sp)
  · change (ready.put 1 (ready.advance 4).pc).reg 12 = _
    simpa (config := {decide := true}) only [CPU.put, CPU.reg, Vector.getElem_set_ne] using
      argSignature.trans (congrArg (fun header => header + 96#64) header)
  · change (ready.put 1 (ready.advance 4).pc).reg 13 = _
    simpa (config := {decide := true}) only [CPU.put, CPU.reg, Vector.getElem_set_ne] using argOutput.trans output
  · change (ready.put 1 (ready.advance 4).pc).mem = _
    exact (Edge.verify.arguments_effect hashed).2.2

open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion)

def verifierBorrow (layout : LinkLayout) (initial : CPU) : BorrowScope :=
  ⟨fun p => (Region.mk (linkedAddress layout + Edge.verify.targetOffset layout) 0x1988).Contains p ∨
    (Region.mk (initial.reg 10) 33).Contains p ∨ (Region.mk (frameSP initial + 272#64) 32).Contains p ∨
    (Region.mk (initial.reg 12 + 96#64) 64).Contains p,
  fun p => (stackRegion (frameSP initial) 1936).Contains p ∨ (Region.mk (initial.reg 14) 8).Contains p⟩

theorem VerifierArguments.scope {layout : LinkLayout} {initial hashed child : CPU}
    (arguments : VerifierArguments layout initial hashed child) :
    scope child = verifierBorrow layout initial := by
  simp only [Discv5.Imported.Secp256k1Verify.RISCV64.scope, Discv5.Imported.Secp256k1Verify.RISCV64.stack, linked, source, Discv5.Imported.Secp256k1Verify.RISCV64.hash, signature, destination, verifierBorrow, arguments.ip,
    arguments.stackPtr, arguments.keyPtr, arguments.digestPtr, arguments.signaturePtr, arguments.outputPtr]

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Discv5.Reseed.RISCV64 (SamePermission read64_of_bytes)
open Discv5.Imported.Secp256k1Verify.RISCV64
  (LiftTable CurveConstants images fetchRegion image_fits image_address imageOffset
    orderRecordOffset inverseExponentOffset halfOrderOffset generatorOffset fieldOneOffset)

def verifierRegion (base : Addr) : Region := ⟨base, 0x1988⟩

structure VerifierResident (base : Addr) (m : Memory) : Prop where
  code : Linked.Loaded (images base) m
  lift : LiftTable ⟨base, Vector.replicate 32 0, m⟩
  curve : CurveConstants ⟨base, Vector.replicate 32 0, m⟩

theorem verifier_image_byte {base : Addr} (extent : (verifierRegion base).Valid)
    (r : Discv5.Imported.Secp256k1Verify.RISCV64.Image) (k : Nat) (fit : k < (fetchRegion base r).bytes) :
    (verifierRegion base).Contains ((images base).address r + BitVec.ofNat 64 k) := by
  have full := image_fits base r
  rw [image_address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ extent _ (by change _ < 0x1988; omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem verifier_resident_after_frame {base : Addr} {initial out : CPU}
    (resident : VerifierResident base initial.mem) (extent : (verifierRegion base).Valid)
    (bytes : ∀ p, (verifierRegion base).Contains p → out.mem.read8 p = initial.mem.read8 p)
    (permissions : SamePermission initial out) : VerifierResident base out.mem := by
  have word (off : Nat) (inImage : off + 8 ≤ 0x1988) :
      out.mem.read64 (base + BitVec.ofNat 64 off) = initial.mem.read64 (base + BitVec.ofNat 64 off) := by
    apply read64_of_bytes
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have inside := j.isLt
    exact bytes _ (caller_region_contains_offset _ extent _ (by change _ < 0x1988; omega))
  have limbs (off : Nat) (inImage : off + 32 ≤ 0x1988) :
      (readLimbs out.mem (base + BitVec.ofNat 64 off)).value =
        (readLimbs initial.mem (base + BitVec.ofNat 64 off)).value := by
    unfold readLimbs
    simp only [word off (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      word (off + 8) (by omega), word (off + 16) (by omega), word (off + 24) (by omega)]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro r i hi
    change UInt8.ofBitVec (out.mem.read8 ((images base).address r + BitVec.ofNat 64 i)) = _
    rw [bytes _ (verifier_image_byte extent r i (by change i < byteLength ((images base).bytes r) + 2; omega))]
    exact resident.code.bytes r i hi
  · intro r i hi
    change ((out.mem.perm _).w && !(out.mem.perm _).x) = false
    rw [← permissions]
    exact resident.code.readOnly r i hi
  · exact ⟨(limbs 0x17b8 (by decide)).trans resident.lift.modulus,
      (congrArg BitVec.toNat (word 0x17d8 (by decide))).trans resident.lift.inverse,
      (limbs 0x1800 (by decide)).trans resident.lift.r2, (limbs 0x18e8 (by decide)).trans resident.lift.seven,
      (limbs 0x17e0 (by decide)).trans resident.lift.one, (limbs 0x1928 (by decide)).trans resident.lift.exponent⟩
  · have c := resident.curve
    exact ⟨(limbs orderRecordOffset (by decide)).trans c.orderValue,
      (word (orderRecordOffset + 32) (by decide)).trans c.orderInverse,
      (limbs (orderRecordOffset + 40) (by decide)).trans c.orderOne,
      (limbs (orderRecordOffset + 72) (by decide)).trans c.orderR2,
      (limbs inverseExponentOffset (by decide)).trans c.orderExponent,
      (limbs halfOrderOffset (by decide)).trans c.halfOrderValue,
      (limbs generatorOffset (by decide)).trans c.gx,
      (limbs (generatorOffset + 32) (by decide)).trans c.gy,
      (limbs fieldOneOffset (by decide)).trans c.fieldOne,
      (limbs 0x18c8 (by decide)).trans c.b3, (limbs 0x1908 (by decide)).trans c.affineExponent,
      (limbs 0x17b8 (by decide)).trans c.fieldModulus, (word 0x17d8 (by decide)).trans c.fieldInverse,
      (limbs 0x1800 (by decide)).trans c.fieldRadixSquare⟩

open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite)
open Discv5.Hash.RISCV64 (HashSchedule wrapperStack wrapperFrame)

structure VerifierImageSeparation (physical : TranslatedMemory) (linked : LinkLayout) (initial : CPU) : Prop where
  fits : (verifierRegion (linkedAddress linked + Edge.verify.targetOffset linked)).Valid
  observed : ∀ p, (verifierRegion (linkedAddress linked + Edge.verify.targetOffset linked)).Contains p → physical.observed p
  offSaved : ∀ p, (verifierRegion (linkedAddress linked + Edge.verify.targetOffset linked)).Contains p →
    ∀ i < 104, p ≠ frameSP initial + BitVec.ofNat 64 i
  offPayload : ∀ p, (verifierRegion (linkedAddress linked + Edge.verify.targetOffset linked)).Contains p →
    ∀ i < 155, p ≠ frameSP initial + 112#64 + BitVec.ofNat 64 i
  offWrapperStack : ∀ p, (verifierRegion (linkedAddress linked + Edge.verify.targetOffset linked)).Contains p →
    ¬(Region.mk (frameSP initial - 448#64) 448).Contains p
  offSHAStack : ∀ p, (verifierRegion (linkedAddress linked + Edge.verify.targetOffset linked)).Contains p →
    ¬(Region.mk (frameSP initial - 448#64 - 480#64) 480).Contains p
  offDigest : ∀ p, (verifierRegion (linkedAddress linked + Edge.verify.targetOffset linked)).Contains p →
    ¬(Region.mk (frameSP initial + 272#64) 32).Contains p

set_option maxRecDepth 25000 in
set_option maxHeartbeats 5500000 in
theorem verifier_resident_from_hash {physical : TranslatedMemory} {ordinary : Addr → Prop}
    {entered prior readyNative final : RegisterMachine} {initial domain challenge ephemeral before hashed : CPU}
    {linked : LinkLayout} {copyPeers : ∀ copy, CopyPeers physical ordinary linked copy}
    {prefixPeers argumentPeers : List (Option (PeerWrite physical ordinary))}
    {callPeer : Option (PeerWrite physical ordinary)}
    {schedule : let child := hashEntry linked (Edge.digest.prepare before)
      HashSchedule (hashLayout physical child) ordinary (hashImage linked) (hashCallView physical child child)}
    (previous : CopyPrefix physical ordinary entered initial linked copyPeers prefixPeers .destination prior ephemeral)
    (fourth : CopyStage physical ordinary entered initial linked .destination (copyPeers .destination)
      prior readyNative ephemeral before)
    (copies : CopySequence initial domain challenge ephemeral before)
    (hashRun : HashStage physical ordinary linked entered readyNative final initial before hashed argumentPeers callPeer schedule)
    (placement : VerifierImageSeparation physical linked initial)
    (resident : VerifierResident (linkedAddress linked + Edge.verify.targetOffset linked) initial.mem) :
    VerifierResident (linkedAddress linked + Edge.verify.targetOffset linked)
      (verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)).mem := by
  let child := verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)
  let hashChild := hashEntry linked (Edge.digest.prepare before)
  have verifyArgs := verifier_arguments_after_hash copies hashRun.returns hashRun.pc
  have after : VerifierResident (linkedAddress linked + Edge.verify.targetOffset linked) hashed.mem := by
    apply verifier_resident_after_frame resident placement.fits _ hashRun.state.permissions
    intro p inImage
    have hashSP : hashChild.reg 2 = frameSP initial := hash_child_stack copies
    have hashOutput : hashChild.reg 12 = frameSP initial + 272#64 := (hash_arguments_from_copies copies linked).2.2.1
    have offWrapper : ¬(wrapperStack hashChild).Contains p := by
      unfold wrapperStack wrapperFrame
      rw [hashSP]
      exact placement.offWrapperStack p inImage
    have offStack : ¬(Region.mk (wrapperFrame hashChild - 480#64) 480).Contains p := by
      unfold wrapperFrame
      rw [hashSP]
      exact placement.offSHAStack p inImage
    have offDigest : ¬(Region.mk (hashChild.reg 12) 32).Contains p := by
      rw [hashOutput]
      exact placement.offDigest p inImage
    exact (hashRun.frame p offWrapper offStack offDigest).trans
      (previous.destination_byte fourth p (placement.observed p inImage) (placement.offSaved p inImage)
        (placement.offPayload p inImage))
  change VerifierResident _ child.mem
  rw [verifyArgs.mem]
  exact after

end Discv5.IDVerify.RISCV64
