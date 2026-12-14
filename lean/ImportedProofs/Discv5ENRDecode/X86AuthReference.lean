import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86VerifyBranch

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

open EthLib.Networking.Enr (readAddress readPort KEY_IP KEY_UDP KEY_IP6 KEY_UDP6)
open EthLib.Serialization.Rlp (encode)

def checkedRecord (record : Enr) (key : ByteArray) (bytes : List UInt8) : CheckedRecord :=
  ⟨record, key, keccak256 ⟨bytes.toArray⟩, optionalField (readAddress record KEY_IP 4),
    optionalField (readPort record KEY_UDP), optionalField (readAddress record KEY_IP6 16),
    optionalField (readPort record KEY_UDP6)⟩

theorem RequiredRecord.authenticate (required : RequiredRecord wire rows record key)
    (enough : 10240 ≤ capacity) (point : decompressKey key.data.toList = some bytes)
    (encoding : encode record.content = .ok data) :
    reference capacity wire =
      if validSignature key data record then .checked (checkedRecord record key bytes) else .invalidRecord := by
  have small : ¬record.pairs.length > 128 := Nat.not_lt.mpr required.count
  unfold reference referenceUsing
  rw [if_neg (Nat.not_lt.mpr enough), required.decoded]
  change (match checkV4 record with
    | none => Outcome.invalidRecord | some r => Outcome.checked r) = _
  simp only [checkV4, checkV4Using, required.size, small, required.identity, required.publicKey,
    required.length, ne_eq, not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true,
    if_false, bind, Option.bind, point, encoding, Except.toOption]
  unfold validSignature
  cases verifySignature key.data.toList (keccak256 data).toArray.toList record.signature.data.toList <;> rfl

theorem EntryRights.accept (h : EntryRights base layout a s)
    (pc : t.rip = base + 1154#64) (f : Frame s t) (image : loaded (chunks layout) base t) :
    ∃ events out, Limited 16 (family base layout) a t events out ∧
      events = blockEvents base .at1154 {} ++ leaveEvents base s ∧
      Returned s (success t) out ∧ out.regs.get .rax = 0 ∧ out.mem = t.mem := by
  have start := run_success a t f.live (by
    rw [pc, BitVec.add_assoc]
    exact (h.code.code 1163 (by rw [size_eq]; decide)).1)
  have first := start.replay (b := .at1154) pc image h.code
  have top : (success t).rip = base + 1163#64 := by
    simp only [success, jumpTo, zeroStatus, pc, BitVec.add_assoc]; rfl
  have post : Frame s (success t) := ⟨f.live, f.stack, f.link, f.saved⟩
  have done := leave_effect s (success t) post.live h.target post.stack post.link post.saved
  have tail := leave_replay top (first.keeps_code ⟨h.code.code, h.code.separate⟩ image) h.code
    (leave_grants post.live post.stack h.restore) done.live
  have head : parentTrace Block.at1154.ops t = blockEvents base .at1154 {} := trace1154 f.live rfl pc
  exact ⟨_, _, ⟨first.append tail, by
    rw [List.length_append, Crypto.P256.PointLoad.X86_64.parent_trace_length,
      Crypto.P256.PointLoad.X86_64.parent_trace_length]
    decide⟩, by rw [head, leave_events post top], done, done.status, done.memory⟩

end Discv5.ENRDecode.X86_64
