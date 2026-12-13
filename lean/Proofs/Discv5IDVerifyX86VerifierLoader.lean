import Proofs.Discv5IDVerifyX86HashLoader
import Proofs.Discv5IDVerifyX86ThroughVerifier

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope Region)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Environment)
open Discv5.Hash.X86_64 (modeledABI)
open Discv5.Imported.Secp256k1Verify.X86_64 (scope linked stack link input hash signature output)

structure VerifyBoundary (base : Val) (layout : LinkLayout) (initial child : Cpu) : Prop where
  ip : child.rip = base + BitVec.ofInt 64 (verifyOffset layout)
  stackPtr : child.regs.get .rsp = initial.regs.get .rsp - 256#64
  keyPtr : child.regs.get .rdi = initial.regs.get .rdi
  hashPtr : child.regs.get .rsi = initial.regs.get .rsp - 248#64 + 160#64
  signaturePtr : child.regs.get .rdx = initial.regs.get .rdx + 96#64
  outputPtr : child.regs.get .rcx = initial.regs.get .r8
  live : child.ms = none
  linkWord : child.mem.readSize .q (child.regs.get .rsp) = base + 0x99#64

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem verifier_boundary_after_hash {base : Val} {layout : LinkLayout}
    {initial domain challenge ephemeral before hashed : Cpu}
    (copies : CopySequence base initial domain challenge ephemeral before)
    (live : initial.ms = none)
    (abi : modeledABI (Edge.digest.enter layout base (execute digestSetup before)) hashed)
    (hashedLive : hashed.ms = none) :
    VerifyBoundary base layout initial (verifierCall layout base (execute verifySetup hashed)) := by
  let ready := execute verifySetup hashed
  obtain ⟨sp, key, header, result⟩ := hash_return_registers copies.destinationResult.live abi
  obtain ⟨_, _, _, _, _, _, _, _, _, payload, publicKey, headerPtr, outputPtr⟩ := copies.arguments live
  have prepared := verify_setup_effect hashed hashedLive
  have stack : ready.regs.get .rsp = initial.regs.get .rsp - 248#64 :=
    (prepared.retained .rsp (by decide) (by decide) (by decide) (by decide)).trans (sp.trans payload)
  refine ⟨rfl, ?_, prepared.key.trans (key.trans publicKey), ?_, ?_, prepared.output.trans (result.trans outputPtr),
    prepared.live, ?_⟩
  · change ready.regs.get .rsp - 8#64 = _
    rw [stack, BitVec.sub_sub]
    rfl
  · exact prepared.hash.trans (congrArg (fun v => v + 160#64) (sp.trans payload))
  · exact prepared.signature.trans (congrArg (fun v => v + 96#64) (header.trans headerPtr))
  · change (ready.mem.writeSize .q (ready.regs.get .rsp - 8#64) _).readSize .q (ready.regs.get .rsp - 8#64) = _
    rw [Discv5.Bucket.X86_64.read_write_word]
    rfl

def verifyBorrow (base : Val) (layout : LinkLayout) (initial : Cpu) : BorrowScope :=
  ⟨fun p => (Region.mk (initial.regs.get .rdi) 33).Contains p ∨
      (Region.mk (initial.regs.get .rsp - 248#64 + 160#64) 32).Contains p ∨
      (Region.mk (initial.regs.get .rdx + 96#64) 64).Contains p ∨
      (Region.mk (base + BitVec.ofInt 64 (verifyOffset layout)) 0x1998).Contains p ∨
      (hashLinkRegion initial).Contains p,
    fun p => (stackRegion (initial.regs.get .rsp - 256#64) 1808).Contains p ∨
      (Region.mk (initial.regs.get .r8) 8).Contains p⟩

theorem VerifyBoundary.scope {base : Val} {layout : LinkLayout} {initial child : Cpu}
    (arguments : VerifyBoundary base layout initial child) : scope child = verifyBorrow base layout initial := by
  simp only [Discv5.Imported.Secp256k1Verify.X86_64.scope, linked, Discv5.Imported.Secp256k1Verify.X86_64.stack, link, input, Discv5.Imported.Secp256k1Verify.X86_64.hash, signature, Discv5.Imported.Secp256k1Verify.X86_64.output, verifyBorrow, hashLinkRegion,
    arguments.ip, arguments.stackPtr, arguments.keyPtr, arguments.hashPtr, arguments.signaturePtr, arguments.outputPtr]

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement read_word_of_agreement)
open Crypto.X86_64.FieldReplay (loaded)
open Discv5.Imported.Secp256k1Verify.X86_64
  (fullFamily image_address image_fits orderRecordOffset inverseExponentOffset halfOrderOffset
    generatorOffset fieldOneOffset)

def verifierRegion (base : Val) : Region := ⟨base, 0x1998⟩

structure VerifierResident (base : Val) (mem : Mem) : Prop where
  code : ∀ r, loaded ((fullFamily base).bytes r) ((fullFamily base).address r) { (default : Cpu) with mem := mem }
  curve : Verify.CurveConstants { (default : Cpu) with rip := base, mem := mem }
  field : Verify.FieldConstants { (default : Cpu) with rip := base, mem := mem }
  montgomeryOne : (readLimbs mem (base + 0x17f0#64)).value =
    Crypto.P256.ModPow.encodeMont Discv5.Imported.Secp256k1LiftX.prime 1
  montgomeryR2 : (readLimbs mem (base + 0x1810#64)).value = 0x1000007a2000e90a1
  montgomerySeven : (readLimbs mem (base + 0x18f8#64)).value =
    Crypto.P256.ModPow.encodeMont Discv5.Imported.Secp256k1LiftX.prime 7
  squareExponent : (readLimbs mem (base + 0x1938#64)).value = Discv5.Imported.Secp256k1LiftX.sqrtExponent

theorem verifier_resident_after_frame {base : Val} {initial out : Mem}
    (resident : VerifierResident base initial) (fit : (verifierRegion base).Valid)
    (bytes : ∀ p, (verifierRegion base).Contains p → out.read p = initial.read p) :
    VerifierResident base out := by
  have limbs (off : Nat) (inside : off + 32 ≤ 0x1998) :
      readLimbs out (base + BitVec.ofNat 64 off) = readLimbs initial (base + BitVec.ofNat 64 off) := by
    apply read_limbs_of_agreement initial out (regionSlice (verifierRegion base) off 32)
      (regionSlice_valid _ _ _ fit inside) (by change 32 ≤ 32; decide)
    exact fun p hit => bytes p (regionSlice_inside _ _ _ fit inside p hit)
  have word (off : Nat) (inside : off + 8 ≤ 0x1998) :=
    read_word_of_agreement initial out (verifierRegion base) fit bytes off inside
  refine ⟨?_, ?_, ?_,
    (congrArg _ (limbs 0x17f0 (by decide))).trans resident.montgomeryOne,
    (congrArg _ (limbs 0x1810 (by decide))).trans resident.montgomeryR2,
    (congrArg _ (limbs 0x18f8 (by decide))).trans resident.montgomerySeven,
    (congrArg _ (limbs 0x1938 (by decide))).trans resident.squareExponent⟩
  · intro r i hi
    have inside := image_fits base r
    have seen : (verifierRegion base).Contains ((fullFamily base).address r + BitVec.ofNat 64 i) := by
      rw [image_address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ fit _ (by change _ < 0x1998; omega)
    change UInt8.ofBitVec (out.read _) = _
    rw [bytes _ seen]
    exact resident.code r i hi
  · have curve := resident.curve
    constructor
    · exact (congrArg _ (limbs orderRecordOffset (by decide))).trans curve.orderValue
    · exact (word (orderRecordOffset + 32) (by decide)).trans curve.orderInverse
    · exact (congrArg _ (limbs (orderRecordOffset + 40) (by decide))).trans curve.orderOne
    · exact (congrArg _ (limbs (orderRecordOffset + 72) (by decide))).trans curve.orderR2
    · exact (congrArg _ (limbs inverseExponentOffset (by decide))).trans curve.orderExponent
    · exact (congrArg _ (limbs halfOrderOffset (by decide))).trans curve.halfOrderValue
    · exact (congrArg _ (limbs generatorOffset (by decide))).trans curve.gx
    · exact (congrArg _ (limbs (generatorOffset + 32) (by decide))).trans curve.gy
    · exact (congrArg _ (limbs fieldOneOffset (by decide))).trans curve.fieldOne
    · exact (congrArg _ (limbs 0x18d8 (by decide))).trans curve.b3
  · have field := resident.field
    exact ⟨(congrArg _ (limbs 0x17c8 (by decide))).trans field.modulus,
      (word 0x17e8 (by decide)).trans field.inverse, (congrArg _ (limbs 0x17f0 (by decide))).trans field.one,
      (congrArg _ (limbs 0x18d8 (by decide))).trans field.tripleB,
      (congrArg _ (limbs 0x1918 (by decide))).trans field.exponent⟩

open Discv5.Hash.X86_64 (writableStack digestOutput)

structure VerifierImageSeparation (outer : BorrowScope) (base : Val) (layout : LinkLayout)
    (initial : Cpu) : Prop where
  fit : (verifierRegion (base + BitVec.ofInt 64 (verifyOffset layout))).Valid
  holds : ∀ p, (verifierRegion (base + BitVec.ofInt 64 (verifyOffset layout))).Contains p → outer.protected p
  offSaved : ∀ p, (verifierRegion (base + BitVec.ofInt 64 (verifyOffset layout))).Contains p →
    48 ≤ (p - savedBase initial).toNat
  offPayload : ∀ p, (verifierRegion (base + BitVec.ofInt 64 (verifyOffset layout))).Contains p →
    ∀ i < 155, p ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i
  offLink : ∀ p, (verifierRegion (base + BitVec.ofInt 64 (verifyOffset layout))).Contains p →
    ∀ i < 8, p ≠ initial.regs.get .rsp - 256#64 + BitVec.ofNat 64 i
  offDigest : ∀ p, (verifierRegion (base + BitVec.ofInt 64 (verifyOffset layout))).Contains p →
    ¬(Region.mk (initial.regs.get .rsp - 248#64 + 160#64) 32).Contains p
  offHashStack : ∀ p, (verifierRegion (base + BitVec.ofInt 64 (verifyOffset layout))).Contains p →
    ¬(Region.mk (initial.regs.get .rsp - 256#64 - 904#64) 904).Contains p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem verifier_byte_from_initial {outer : BorrowScope} {env : Environment outer}
    {base sha keccak : Val} {layout : LinkLayout} {authority : Authority} {shaWord keccakWord : UInt32}
    {t td tc te tf : Nat} {initial domain challenge ephemeral before hashed : Cpu}
    (live : initial.ms = none)
    (first : CopyStage env base layout authority .domain t td initial domain)
    (second : CopyStage env base layout authority .challenge td tc domain challenge)
    (third : CopyStage env base layout authority .ephemeral tc te challenge ephemeral)
    (fourth : CopyStage env base layout authority .destination te tf ephemeral before)
    (hashedRun : HashStage env base layout authority sha keccak shaWord keccakWord tf initial before hashed)
    (p : Val) (held : outer.protected p)
    (offSaved : 48 ≤ (p - savedBase initial).toNat)
    (offPayload : ∀ i < 155, p ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i)
    (offLink : ∀ i < 8, p ≠ initial.regs.get .rsp - 256#64 + BitVec.ofNat 64 i)
    (offHashStack : ¬(Region.mk (initial.regs.get .rsp - 256#64 - 904#64) 904).Contains p)
    (offDigest : ¬(Region.mk (initial.regs.get .rsp - 248#64 + 160#64) 32).Contains p) :
    (verifierCall layout base (execute verifySetup hashed)).mem.read p = initial.mem.read p := by
  let hashedEntry := Edge.digest.enter layout base (execute digestSetup before)
  let child := verifierCall layout base (execute verifySetup hashed)
  let ready := execute verifySetup hashed
  have copies : CopySequence base initial domain challenge ephemeral before :=
    ⟨first.result, second.result, third.result, fourth.result⟩
  have past := CopyPrefix.destination (CopyPrefix.ephemeral (CopyPrefix.challenge first) second) third
  have hashArgs := digest_boundary_after_copies past fourth live
  have verifyArgs := verifier_boundary_after_hash copies live hashedRun.abi hashedRun.live
  have prepared := verify_setup_effect hashed hashedRun.live
  have hashStack : ¬(writableStack hashedEntry).Contains p := by
    change ¬(Region.mk (hashedEntry.regs.get .rsp - 904#64) 904).Contains p
    rw [show hashedEntry.regs.get .rsp = _ from hashArgs.stack]
    exact offHashStack
  have hashOutput : ¬(digestOutput hashedEntry).Contains p := by
    change ¬(Region.mk (hashedEntry.regs.get .rdx) 32).Contains p
    rw [show hashedEntry.regs.get .rdx = _ from hashArgs.output]
    exact offDigest
  have noWrite (j : Nat) (inside : j < 8) :
      p ≠ ready.regs.get .rsp - 8#64 + BitVec.ofNat 64 j := by
    change p ≠ child.regs.get .rsp + BitVec.ofNat 64 j
    rw [verifyArgs.stackPtr]
    exact offLink j inside
  have offHashLink (j : Nat) (inside : j < 8) :
      p ≠ initial.regs.get .rsp - 248#64 - 8#64 + BitVec.ofNat 64 j := by
    rw [BitVec.sub_sub]
    exact offLink j inside
  change (ready.mem.writeSize .q (ready.regs.get .rsp - 8#64) _).read p = _
  rw [Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside, prepared.memory]
  swap
  · exact noWrite
  exact (hashedRun.frame p held hashStack hashOutput).trans
    (hash_bytes_after_copies live first second third fourth p held offSaved
      offPayload offHashLink)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem verifier_resident_from_hash {outer : BorrowScope} {env : Environment outer}
    {base sha keccak : Val} {layout : LinkLayout} {authority : Authority} {shaWord keccakWord : UInt32}
    {t td tc te tf : Nat} {initial domain challenge ephemeral before hashed : Cpu}
    (live : initial.ms = none)
    (first : CopyStage env base layout authority .domain t td initial domain)
    (second : CopyStage env base layout authority .challenge td tc domain challenge)
    (third : CopyStage env base layout authority .ephemeral tc te challenge ephemeral)
    (fourth : CopyStage env base layout authority .destination te tf ephemeral before)
    (hashedRun : HashStage env base layout authority sha keccak shaWord keccakWord tf initial before hashed)
    (placement : VerifierImageSeparation outer base layout initial)
    (resident : VerifierResident (base + BitVec.ofInt 64 (verifyOffset layout)) initial.mem) :
    VerifierResident (base + BitVec.ofInt 64 (verifyOffset layout))
      (verifierCall layout base (execute verifySetup hashed)).mem := by
  apply verifier_resident_after_frame resident placement.fit
  intro p inImage
  exact verifier_byte_from_initial live first second third fourth hashedRun p (placement.holds p inImage)
    (placement.offSaved p inImage) (placement.offPayload p inImage) (placement.offLink p inImage)
    (placement.offHashStack p inImage) (placement.offDigest p inImage)

end Discv5.IDVerify.X86_64
