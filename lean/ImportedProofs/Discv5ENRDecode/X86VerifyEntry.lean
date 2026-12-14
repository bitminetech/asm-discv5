import ImportedProofs.Discv5ENRDecode.X86VerifyImage

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {p : Val} {extent : Nat}

open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.Baseline (CallAccess)

open Discv5.IDVerify.X86_64 (VerifierResident verifierRegion verifier_resident_after_frame
  native_input hash_digest_octets)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)
variable {child : Authority} {trace : List Event} {back : Val}

theorem VerifyBoundary.entry (b : VerifyBoundary p back s t)
    (place : VerifyPlacement p s a) (resident : VerifierResident p t.mem)
    (aligned : (callSlot s).toNat % 16 = 8)
    (target : canonical back = true) (external : ¬(verifierRegion p).Contains back) :
    Discv5.Imported.Secp256k1Verify.X86_64.Entry t a ∧ ScopedAuthority (Discv5.Imported.Secp256k1Verify.X86_64.scope t) a ∧ Discv5.Imported.Secp256k1Verify.X86_64.CurveConstants t ∧ Discv5.Imported.Secp256k1Verify.X86_64.FieldConstants t := by
  have image : Discv5.Imported.Secp256k1Verify.X86_64.linked t = verifierRegion p := by rw [Discv5.Imported.Secp256k1Verify.X86_64.linked, b.ip]; rfl
  have input : Discv5.Imported.Secp256k1Verify.X86_64.input t = pointInput s := by rw [Discv5.Imported.Secp256k1Verify.X86_64.input, b.key]; rfl
  have hash : Discv5.Imported.Secp256k1Verify.X86_64.hash t = verifyHash s := by rw [Discv5.Imported.Secp256k1Verify.X86_64.hash, b.digest]; rfl
  have signature : Discv5.Imported.Secp256k1Verify.X86_64.signature t = verifySignatureBytes s := by rw [Discv5.Imported.Secp256k1Verify.X86_64.signature, b.signature]; rfl
  have output : Discv5.Imported.Secp256k1Verify.X86_64.output t = verifyOutput s := by rw [Discv5.Imported.Secp256k1Verify.X86_64.output, b.output]; rfl
  have stack : Discv5.Imported.Secp256k1Verify.X86_64.stack t = verifyStack s := by rw [Discv5.Imported.Secp256k1Verify.X86_64.stack, b.sp]; rfl
  have link : Discv5.Imported.Secp256k1Verify.X86_64.link t = pointLink s := by rw [Discv5.Imported.Secp256k1Verify.X86_64.link, b.sp]; rfl
  have curve : Discv5.Imported.Secp256k1Verify.X86_64.CurveConstants t := by
    have h := resident.curve
    constructor <;> rw [b.ip]
    exact h.orderValue
    exact h.orderInverse
    exact h.orderOne
    exact h.orderR2
    exact h.orderExponent
    exact h.halfOrderValue
    exact h.gx
    exact h.gy
    exact h.fieldOne
    exact h.b3
  have field : Discv5.Imported.Secp256k1Verify.X86_64.FieldConstants t := by
    have h := resident.field
    constructor <;> rw [b.ip]
    exact h.modulus
    exact h.inverse
    exact h.one
    exact h.tripleB
    exact h.exponent
  refine ⟨?_, ?_, curve, field⟩
  · constructor
    · exact b.live
    · intro r; rw [b.ip]; exact resident.code (.basic r)
    · rw [b.ip]; exact place.image.code
    · rw [image]; exact place.image.read
    · rw [input]; exact place.key
    · rw [hash]; exact place.digest
    · rw [signature]; exact place.signature
    · rw [output]; exact place.output
    · rw [stack]; exact place.read
    · rw [stack]; exact place.write
    · rw [link]; exact place.link
    · rw [b.sp]; exact place.room
    · rw [b.sp]; exact aligned
    · rw [stack, input]; exact fun q h => place.separate q (.inl h.1) (.inl h.2)
    · rw [stack, hash]; exact fun q h => place.separate q (.inl h.1) (.inr (.inl h.2))
    · rw [stack, signature]; exact fun q h => place.separate q (.inl h.1) (.inr (.inr (.inl h.2)))
    · rw [stack, output]; exact place.distinct
    · rw [stack, image]; exact fun q h => place.separate q (.inl h.1) (.inr (.inr (.inr (.inl h.2))))
    · rw [output, input]; exact fun q h => place.separate q (.inr h.1) (.inl h.2)
    · rw [output, hash]; exact fun q h => place.separate q (.inr h.1) (.inr (.inl h.2))
    · rw [output, signature]; exact fun q h => place.separate q (.inr h.1) (.inr (.inr (.inl h.2)))
    · rw [output, image]; exact fun q h => place.separate q (.inr h.1) (.inr (.inr (.inr (.inl h.2))))
    · rw [output, link]; exact fun q h => place.separate q (.inr h.1) (.inr (.inr (.inr (.inr h.2))))
    · rw [b.ret]; exact target
    · rw [image, b.ret]; exact external
    · exact field.modulus
    · rw [Discv5.Imported.Secp256k1Verify.X86_64.globalField, BitVec.add_assoc, show 0x17c8#64 + 32#64 = 0x17e8#64 from rfl, field.inverse]
      rfl
    · rw [Discv5.Imported.Secp256k1Verify.X86_64.globalField, BitVec.add_assoc, b.ip]; exact resident.montgomeryOne
    · rw [Discv5.Imported.Secp256k1Verify.X86_64.globalField, BitVec.add_assoc, b.ip]; exact resident.montgomeryR2
    · rw [b.ip]; exact resident.montgomerySeven
    · rw [b.ip]; exact resident.squareExponent
    · exact field.exponent
  · rw [b.scope]; exact place.rights

end Discv5.ENRDecode.X86_64
