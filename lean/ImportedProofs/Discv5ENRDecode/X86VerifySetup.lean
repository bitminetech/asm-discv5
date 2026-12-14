import ImportedProofs.Discv5ENRDecode.X86VerifyInvoke
import ImportedProofs.Discv5ENRDecode.X86DigestStep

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

def verifySetup (t : Cpu) :=
  moveAddress (moveAddress (moveAddress (moveAddress t .rdi .r12 32 5)
    .rsi .rbp 440 7) .rdx .rbp 8 4) .rcx .rbp 472 7

def verifyChild (base : Val) (layout : LinkLayout) (t : Cpu) :=
  Edge.verify.enter layout base (verifySetup t)

theorem verify_arguments (r : ParseRegisters s t) :
    VerifyBoundary (verifyBase base layout) (base + 1139#64) s (verifyChild base layout t) := by
  have regs : ParseRegisters s (verifySetup t) :=
    ⟨r.live, r.forward, r.stack, r.input, r.scratch, r.output⟩
  have arg {v : Cpu} (state : ParseRegisters s v)
      (key : v.regs.get .rdi = compressedPtr s) (digest : v.regs.get .rsi = digestPtr s)
      (signature : v.regs.get .rdx = signaturePtr s) (out : v.regs.get .rcx = verdictPtr s) :
      VerifyBoundary (verifyBase base layout) (base + 1139#64) s (Edge.verify.enter layout base v) :=
    ⟨rfl, key, digest, signature, out, state.push, Edge.verify.link base layout v, state.live⟩
  apply arg regs
  · change t.regs.get .r12 + 32#64 = _
    rw [r.output]; rfl
  · change t.regs.get .rbp + 440#64 = _
    rw [r.scratch]; rfl
  · change t.regs.get .rbp + 8#64 = _
    rw [r.scratch]; rfl
  · change t.regs.get .rbp + 472#64 = _
    rw [r.scratch]; rfl

theorem ScanState.verify_setup (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 1111#64) :
    LinkedReplay (family base layout) a t (parentTrace Block.at1111.ops t) (verifySetup t) ∧
    ScanState s (verifySetup t) a off wire rows ∧ (verifySetup t).rip = base + 1134#64 := by
  have key := run_lea a t .rdi .r12 32 5 r.regs.live
  have digest := run_lea a _ .rsi .rbp 440 7 key.live
  have signature := run_lea a _ .rdx .rbp 8 4 digest.live
  have out := run_lea a _ .rcx .rbp 472 7 signature.live
  have run : Run a t Block.at1111.ops (verifySetup t) := key.append (digest.append (signature.append out))
  refine ⟨run.replay (b := .at1111) pc img.parent ctx.mapping.code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ?_⟩
  simp only [verifySetup, moveAddress, pc, BitVec.add_assoc]
  rfl

end Discv5.ENRDecode.X86_64
