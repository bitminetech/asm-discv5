import ImportedProofs.Discv5ENRDecode.X86AuthVerdict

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

inductive AuthPath (base : Val) (layout : LinkLayout) (a pointAuth verifyAuth : Authority)
    (sha keccak : Val) (sw kw : UInt32) (s : Cpu) (off : Nat) (wire : ByteArray) (rows : Array Record) :
    Cpu → Cpu → Prop
  | invalid {t u key trace} (start : PointStep base layout a pointAuth s t u key trace)
      (required : ∃ record, RequiredRecord wire rows record key)
      (fail : decompressKey key.data.toList = none) :
      AuthPath base layout a pointAuth verifyAuth sha keccak sw kw s off wire rows t (pointTest u)
  | checked {t u node v key trace hash}
      (start : PointStep base layout a pointAuth s t u key trace)
      (middle : NodeStep base layout sha keccak sw kw a s (pointTest u) node hash)
      (endPath : VerdictPath base layout a verifyAuth sha keccak sw kw s off wire rows node v)
      (required : ∃ record, RequiredRecord wire rows record key)
      (success : decompressKey key.data.toList ≠ none) :
      AuthPath base layout a pointAuth verifyAuth sha keccak sw kw s off wire rows t v

structure AuthPublication (s t u : Cpu) (checked : CheckedRecord) : Prop where
  node : memoryBytes32 (byteView u.mem) (outputBase s) = checked.nodeId.map UInt8.toBitVec
  tail : Unchanged (outputWrite s t.mem 128 (localRead s t.mem 16)) u.mem (compressedPtr s) 3176

theorem ScanResult.authenticate (res : ScanResult s t off wire rows initial record key)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (img : AuthImages base layout sha keccak sw kw t) (pc : t.rip = base + 929#64)
    (h : AuthContext base layout a pointAuth verifyAuth sha keccak sw kw s off wire)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) (enough : 10240 ≤ capacity) :
    ∃ u, AuthPath base layout a pointAuth verifyAuth sha keccak sw kw s off wire rows t u ∧
      Stable a t u ∧ Frame s u ∧
      ((u.rip = base + 1158#64 ∧ reference capacity wire = .invalidRecord) ∨
       (u.rip = base + 1154#64 ∧ ∃ bytes, reference capacity wire = .checked (checkedRecord record key bytes) ∧
          AuthPublication s t u (checkedRecord record key bytes))) := by
  obtain ⟨point, _, first, stable, state, keep, choice⟩ :=
    res.point r ctx img.caller pc h.point img.point enough
  rcases choice with rejected | ⟨here, bytes, success, payload⟩
  · exact ⟨_, .invalid first ⟨record, res.required⟩ rejected.2.2, stable, state.frame, .inl ⟨rejected.1, rejected.2.1⟩⟩
  obtain ⟨node, _, middle, same, ready, next, tail, digest⟩ :=
    state.node ctx (stable.scan ctx img.caller) here h.node (stable.hash h.node.mapping img.hash)
      h.point.apart payload
  have fixed := stable.trans same
  have header := fixed.code (h.header.authority ctx.mapping.toClearRights) img.header
  have hash := fixed.hash h.digest.mapping img.hash
  have verifier := fixed.verifier h.verify.code img.verify
  have keyBefore := (r.point_setup ctx img.caller pc).2.2.2.2.2.2
  have through := (keep.subrange (by decide : 32 + 3176 ≤ 3208)).trans tail
  have keyAtNode := sameKey (s := s) (show Unchanged (pointSetup t).mem node.mem (compressedPtr s) 33 from
    fun i hi => through i (by omega))
  obtain ⟨u, last, preserved, frame, output, status⟩ := ready.verdict ctx (fixed.scan ctx img.caller)
    next h hash header verifier parsed shape res.required (keyAtNode.trans (keyBefore.trans res.key)) enough success
  refine ⟨u, .checked first middle last ⟨record, res.required⟩ (by rw [success]; exact Option.some_ne_none _), fixed.trans preserved, frame, ?_⟩
  rcases status with ⟨yes, checked⟩ | bad
  · refine .inr ⟨yes, bytes, checked, output.node_id.trans digest, ?_⟩
    rw [← first.call.count]
    exact through.trans (output.subrange (by decide : 32 + 3176 ≤ 3208))
  · exact .inl bad

end Discv5.ENRDecode.X86_64
