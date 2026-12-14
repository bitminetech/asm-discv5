import ImportedProofs.Discv5ENRDecode.X86ContentStep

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

structure AuthContext (base : Val) (layout : LinkLayout) (a pointAuth verifyAuth : Authority)
    (sha keccak : Val) (sw kw : UInt32) (s : Cpu) (off : Nat) (wire : ByteArray) : Prop where
  point : PointContext base layout a pointAuth s off wire
  node : NodeContext base sha keccak sw kw a s off wire
  buffer : WorkBuffer base a s off wire
  header : HeaderMapping base layout a s
  digest : DigestContext base sha keccak sw kw a s off wire
  verify : VerifyContext base layout a verifyAuth s off wire

structure AuthImages (base : Val) (layout : LinkLayout) (sha keccak : Val) (sw kw : UInt32) (t : Cpu) : Prop where
  caller : ScanImages base layout t
  point : PointImage (pointBase base layout) t
  hash : HashResident (hashBase base) sha keccak sw kw t
  header : loaded headerImage (headerBase base) t
  verify : VerifierResident (verifyBase base layout) t.mem

inductive SignedPath (base : Val) (layout : LinkLayout) (a : Authority)
    (sha keccak : Val) (sw kw : UInt32) (s : Cpu) (off : Nat) (wire : ByteArray) (rows : Array Record) :
    Cpu → Cpu → Prop
  | run {t signature header content u sig obs suffix digest}
      (first : SignatureStep base layout a s t signature off rows sig)
      (next : ContentStep base layout a s signature header content off wire rows obs suffix)
      (last : DigestStep base layout sha keccak sw kw a s content u wire rows digest) :
      SignedPath base layout a sha keccak sw kw s off wire rows t u

theorem ScanState.signed_path (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 994#64)
    (h : AuthContext base layout a pointAuth verifyAuth sha keccak sw kw s off wire)
    (hash : HashResident (hashBase base) sha keccak sw kw t)
    (code : loaded headerImage (headerBase base) t)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) (required : RequiredRecord wire rows record key)
    (keyBytes : publishedKey s t.mem = key.data.toList) :
    ∃ u, SignedPath base layout a sha keccak sw kw s off wire rows t u ∧
      Stable a t u ∧ ScanState s u a off wire rows ∧ u.rip = base + 1111#64 ∧
      Unchanged t.mem u.mem (outputBase s) 3208 ∧
      ∃ data, encode record.content = .ok data ∧ VerifyBytes s u record key data := by
  have wf := (Discv5.RLPDecode.canonical_table parsed).1
  obtain ⟨sig, _, first, stable, state, next, before, signature⟩ :=
    r.copy_signature ctx img pc h.buffer wf shape required
  have header := stable.code (h.header.authority ctx.mapping.toClearRights) code
  obtain ⟨head, content, _, _, middle, same, ready, here, saved, unchanged, endPtr, data, encoded, payload⟩ :=
    state.content ctx (stable.scan ctx img) next h.buffer h.header header parsed shape required
  have fixed := stable.trans same
  obtain ⟨u, _, last, after, done, finish, out, sigLast, digest⟩ :=
    ready.digest ctx (fixed.scan ctx img) here h.buffer h.digest (fixed.hash h.digest.mapping hash) endPtr payload
  have all := before.trans (saved.trans out)
  have keyKept := sameKey (s := s) (all.subrange (by decide : 32 + 33 ≤ 3208))
  exact ⟨u, .run first middle last, fixed.trans after, done, finish, all,
    data, encoded, keyKept.trans keyBytes, digest, (unchanged.trans sigLast).octets.trans signature⟩

end Discv5.ENRDecode.X86_64
