import ImportedProofs.Discv5ENRDecode.X86VerifyFrame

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
open EthLib.Networking.Enr (Enr)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (memoryBytes32)
variable {record : Enr} {key : ByteArray} {initial : Mem} {capacity : Nat} {bytes : List UInt8}

open Discv5.Imported.Secp256k1Verify (inputOfBytes)
variable {data : ByteArray}

attribute [local irreducible] Discv5.Imported.Secp256k1Verify.reference

def validSignature (key data : ByteArray) (record : Enr) :=
  verifySignature key.data.toList (keccak256 data).toArray.toList record.signature.data.toList

theorem VerifyStep.result (c : VerifyStep base layout a child s t u trace)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (img : ScanImages base layout t) (pc : t.rip = base + 1111#64)
    (w : WorkBuffer base a s off wire) (vals : VerifyBytes s t record key data) :
    u.rip = base + 1139#64 ∧
      (validSignature key data record = true ↔
       u.regs.get .rax = 0#64 ∧ u.mem.readSize .q (verdictPtr s) ≠ 0#64) := by
  have state := (r.verify_setup ctx img pc).2.1
  have args := vals.input ctx w state.regs c.boundary
  have done := c.run.result
  refine ⟨done.pc.trans c.boundary.ret, ?_⟩
  have result := done.result
  rw [args] at result
  rw [done.status, args]
  change decide (Discv5.Imported.Secp256k1Verify.reference (verifyInput key data record) = .checked true) = true ↔ _
  cases answer : Discv5.Imported.Secp256k1Verify.reference (verifyInput key data record) with
  | invalidKey => simp [Discv5.Imported.Secp256k1Verify.Result.status]
  | checked valid =>
    rw [answer] at result
    change u.mem.readSize .q ((verifyChild base layout t).regs.get .rcx) =
      if valid then 1#64 else 0#64 at result
    rw [c.boundary.output] at result
    rw [result]
    cases valid <;> decide

end Discv5.ENRDecode.X86_64
