import ImportedProofs.Discv5ENRDecode.X86Authentication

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
open EthLib.Serialization.Rlp (encode)
open Discv5.Copy.X86_64 (Observation)
open Discv5.RLPHeader.X86_64 (Access)
variable {v : Cpu} {pointAuth verifyAuth : Authority}
  {sha keccak : Val} {sw kw : UInt32}

theorem Unchanged.node_id {m m' : Mem}
    (k : Unchanged m m' (outputBase s) 3208) :
    memoryBytes32 (byteView m') (outputBase s) = memoryBytes32 (byteView m) (outputBase s) := by
  apply Vector.ext
  intro i hi
  simp only [memoryBytes32, Vector.getElem_ofFn, Crypto.X86_64.byteView_read]
  exact k i (by omega)

def VerificationInput (base : Val) (layout : LinkLayout) (wire : ByteArray) (rows : Array Record)
    (t : Cpu) : Prop :=
  ∃ record key data, RequiredRecord wire rows record key ∧ encode record.content = .ok data ∧
    Discv5.Imported.Secp256k1Verify.X86_64.nativeInput (verifyChild base layout t) = verifyInput key data record

inductive VerdictPath (base : Val) (layout : LinkLayout) (a verifyAuth : Authority)
    (sha keccak : Val) (sw kw : UInt32) (s : Cpu) (off : Nat) (wire : ByteArray) (rows : Array Record) :
    Cpu → Cpu → Prop
  | run {t hashed verified u sig branch}
      (first : SignedPath base layout a sha keccak sw kw s off wire rows t hashed)
      (check : VerifyStep base layout a verifyAuth s hashed verified sig)
      (last : Limited 16 (family base layout) a verified branch u)
      (initial : ScanState s t a off wire rows) (start : t.rip = base + 994#64)
      (args : VerificationInput base layout wire rows hashed)
      (events : branch = verdictEvents base s.regs.rsi (verified.regs.get .rax)) :
      VerdictPath base layout a verifyAuth sha keccak sw kw s off wire rows t u

theorem ScanState.verdict (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 994#64)
    (h : AuthContext base layout a pointAuth verifyAuth sha keccak sw kw s off wire)
    (hash : HashResident (hashBase base) sha keccak sw kw t)
    (code : loaded headerImage (headerBase base) t)
    (verifier : VerifierResident (verifyBase base layout) t.mem)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) (required : RequiredRecord wire rows record key)
    (keyBytes : publishedKey s t.mem = key.data.toList)
    (enough : 10240 ≤ capacity) (point : decompressKey key.data.toList = some bytes) :
    ∃ u, VerdictPath base layout a verifyAuth sha keccak sw kw s off wire rows t u ∧
      Stable a t u ∧ Frame s u ∧ Unchanged t.mem u.mem (outputBase s) 3208 ∧
      ((u.rip = base + 1154#64 ∧ reference capacity wire = .checked (checkedRecord record key bytes)) ∨
       (u.rip = base + 1158#64 ∧ reference capacity wire = .invalidRecord)) := by
  obtain ⟨hashed, path, stable, ready, here, keep, data, encoded, vals⟩ :=
    r.signed_path ctx img pc h hash code parsed shape required keyBytes
  have current := stable.scan ctx img
  obtain ⟨verified, _, call⟩ := ready.verify_call ctx current here h.verify (stable.verifier h.verify.code verifier)
  obtain ⟨u, _, branch, traceEq, frame, saved, choice⟩ := call.branch ready ctx current here h.buffer vals h.verify
  have fixed := (stable.trans (call.stable h.verify)).trans branch.1.keeps_unwritable
  have input : VerificationInput base layout wire rows hashed :=
    ⟨record, key, data, required, encoded,
      vals.input ctx h.buffer (ready.verify_setup ctx current here).2.1.regs call.boundary⟩
  refine ⟨u, .run path call branch r pc input traceEq, fixed, frame, keep.trans saved, ?_⟩
  rw [required.authenticate enough point encoded]
  rcases choice with ⟨yes, ok⟩ | ⟨no, bad⟩
  · exact .inl ⟨yes, if_pos ok⟩
  · exact .inr ⟨no, if_neg (by rw [bad]; decide)⟩

end Discv5.ENRDecode.X86_64
