import ImportedProofs.Discv5ENRDecode.X86DigestSetup
import Proofs.Discv5IDVerifyX86VerifierLoader
import Proofs.Discv5IDVerifyX86VerifyInput
import ImportedProofs.Secp256k1Verify.X86_64.Baseline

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

def verifyBase (base : Val) (layout : LinkLayout) := base + BitVec.ofInt 64 (verifyOffset layout)
def verdictPtr (s : Cpu) := workPtr s 472
def verifyStack (s : Cpu) := stackRegion (callSlot s) 1808
def verifyHash (s : Cpu) : Region := ⟨digestPtr s, 32⟩
def verifySignatureBytes (s : Cpu) : Region := ⟨signaturePtr s, 64⟩
def verifyOutput (s : Cpu) : Region := ⟨verdictPtr s, 8⟩

def verifyScope (p : Val) (s : Cpu) : BorrowScope where
  shared q := (pointInput s).Contains q ∨ (verifyHash s).Contains q ∨ (verifySignatureBytes s).Contains q ∨
    (verifierRegion p).Contains q ∨ (pointLink s).Contains q
  exclusive q := (verifyStack s).Contains q ∨ (verifyOutput s).Contains q

structure VerifyMapping (p : Val) (a : Authority) : Prop where
  code : ∀ r, Crypto.X86_64.Linked.CodeAuthority ((Discv5.Imported.Secp256k1Verify.X86_64.family p).bytes r) ((Discv5.Imported.Secp256k1Verify.X86_64.family p).address r) a
  read : PointRead (verifierRegion p) a
  fixed : ∀ q, (verifierRegion p).Contains q → ¬a.writable q

theorem Stable.verifier (f : Stable a t u)
    (m : VerifyMapping p a) (resident : VerifierResident p t.mem) : VerifierResident p u.mem :=
  verifier_resident_after_frame resident m.read.extent (fun q hit => f q (m.fixed q hit))

structure VerifyPlacement (p : Val) (s : Cpu) (a : Authority) : Prop where
  image : VerifyMapping p a
  align : p.toNat % 8 = 0
  key : PointRead (pointInput s) a
  digest : PointRead (verifyHash s) a
  signature : PointRead (verifySignatureBytes s) a
  output : Writable (verifyOutput s) a
  read : PointRead (verifyStack s) a
  write : Writable (verifyStack s) a
  link : PointRead (pointLink s) a
  room : 1808 ≤ (callSlot s).toNat
  separate : ∀ q, (verifyScope p s).exclusive q → ¬(verifyScope p s).shared q
  distinct : (verifyStack s).Disjoint (verifyOutput s)
  rights : ScopedAuthority (verifyScope p s) a

structure VerifyBoundary (p back : Val) (s t : Cpu) : Prop where
  ip : t.rip = p
  key : t.regs.get .rdi = compressedPtr s
  digest : t.regs.get .rsi = digestPtr s
  signature : t.regs.get .rdx = signaturePtr s
  output : t.regs.get .rcx = verdictPtr s
  sp : t.regs.get .rsp = callSlot s
  ret : returnPC t = back
  live : t.ms = none

theorem VerifyBoundary.scope (b : VerifyBoundary p back s t) :
    Discv5.Imported.Secp256k1Verify.X86_64.scope t = verifyScope p s := by
  simp only [Discv5.Imported.Secp256k1Verify.X86_64.scope, Discv5.Imported.Secp256k1Verify.X86_64.input, Discv5.Imported.Secp256k1Verify.X86_64.hash, Discv5.Imported.Secp256k1Verify.X86_64.signature, Discv5.Imported.Secp256k1Verify.X86_64.output, Discv5.Imported.Secp256k1Verify.X86_64.linked, Discv5.Imported.Secp256k1Verify.X86_64.stack, Discv5.Imported.Secp256k1Verify.X86_64.link, b.ip,
    b.key, b.digest, b.signature, b.output, b.sp]
  rfl

end Discv5.ENRDecode.X86_64
