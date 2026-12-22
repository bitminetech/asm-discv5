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

open Discv5.IDVerify.X86_64 (verifierRegion hash_digest_octets)
open Discv5.IDVerify.Supplier.X86_64 (fullFamily)
variable {child : Authority} {trace : List Event} {back : Val}

theorem VerifyBoundary.entry (b : VerifyBoundary p back s t)
    (place : VerifyPlacement p s a) (resident : VerifierResident p s a t.mem)
    (aligned : (callSlot s).toNat % 16 = 8)
    (target : canonical back = true) (external : ¬(verifierRegion p).Contains back) :
    Discv5.IDVerify.Supplier.X86_64.Entry t a ∧ ScopedAuthority (Discv5.IDVerify.Supplier.X86_64.scope t) a := by
  have image : Discv5.IDVerify.Supplier.X86_64.linked t = verifierRegion p := by rw [Discv5.IDVerify.Supplier.X86_64.linked, b.ip]
  have input : Discv5.IDVerify.Supplier.X86_64.input t = pointInput s := by rw [Discv5.IDVerify.Supplier.X86_64.input,Crypto.Secp256k1.Verify.X86_64.keyBuffer, b.key]; rfl
  have hash : Discv5.IDVerify.Supplier.X86_64.hash t = verifyHash s := by rw [Discv5.IDVerify.Supplier.X86_64.hash,Crypto.Secp256k1.Verify.X86_64.messageBuffer, b.digest]; rfl
  have signature : Discv5.IDVerify.Supplier.X86_64.signature t = verifySignatureBytes s := by rw [Discv5.IDVerify.Supplier.X86_64.signature,Crypto.Secp256k1.Verify.X86_64.signatureBuffer, b.signature]; rfl
  have output : Discv5.IDVerify.Supplier.X86_64.output t = verifyOutput s := by rw [Discv5.IDVerify.Supplier.X86_64.output,Crypto.Secp256k1.Verify.X86_64.resultBuffer, b.output]; rfl
  have stack : Discv5.IDVerify.Supplier.X86_64.stack t = verifyStack s := by rw [Discv5.IDVerify.Supplier.X86_64.stack,Crypto.Secp256k1.Verify.X86_64.privateStack, b.sp]; rfl
  have link : Discv5.IDVerify.Supplier.X86_64.link t = pointLink s := by rw [Discv5.IDVerify.Supplier.X86_64.link,Crypto.Secp256k1.Verify.X86_64.returnSlot, b.sp]; rfl
  have mounted : Discv5.IDVerify.Supplier.X86_64.Mounted t.rip (Crypto.Secp256k1.Verify.X86_64.localSP t) a t.mem := by
    rw [b.ip,Crypto.Secp256k1.Verify.X86_64.localSP,b.sp]
    exact resident
  have access : Discv5.IDVerify.Supplier.X86_64.Access t a := by
    constructor
    · exact b.live
    · exact fun r => mounted.code r
    · rw [image]; exact place.image.code
    · exact place.wx
    · rw [image]; exact ⟨place.image.read.extent,place.image.read.read⟩
    · rw [input]; exact ⟨place.key.extent,place.key.read⟩
    · rw [hash]; exact ⟨place.digest.extent,place.digest.read⟩
    · rw [signature]; exact ⟨place.signature.extent,place.signature.read⟩
    · rw [output]; exact ⟨place.output.extent,place.output.write⟩
    · rw [stack]; exact ⟨place.read.extent,place.read.read⟩
    · rw [stack]; exact ⟨place.write.extent,place.write.write⟩
    · rw [link]; exact ⟨place.link.extent,place.link.read⟩
    · rw [b.sp]; exact place.room
    · rw [b.sp]; exact aligned
    · rw [b.key]; exact place.keyAligned
    · rw [b.output]; exact place.outAligned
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
    · change canonical (returnPC t) = true; rw [b.ret]; exact target
    · rw [image]; change ¬(verifierRegion p).Contains (returnPC t); rw [b.ret]; exact external
  exact ⟨access.enter mounted,by rw [b.scope]; exact place.rights⟩

end Discv5.ENRDecode.X86_64
