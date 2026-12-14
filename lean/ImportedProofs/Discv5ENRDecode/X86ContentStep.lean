import ImportedProofs.Discv5ENRDecode.X86AuthReference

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

structure ContentStep (base : Val) (layout : LinkLayout) (a : Authority) (s t u v : Cpu)
    (off : Nat) (wire : ByteArray) (rows : Array Record) (obs : List Access) (copy : List Observation) : Prop where
  setup : LinkedReplay (family base layout) a t (parentTrace Block.at1020.ops t) (headerSetup t)
  header : HeaderRun base layout a s (headerSetup t) u wire rows obs
  suffix : SuffixStep base layout a s u v off wire rows copy
  state : ScanState s t a off wire rows
  pc : t.rip = base + 1020#64
  regs : ParseRegisters s (headerSetup t)
  args : ContentReady s (headerSetup t) wire rows
  edge : edgeTrace .header layout (headerSetup t) = callEvents base (localBase s) layout .header

theorem ScanState.content (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 1020#64) (w : WorkBuffer base a s off wire)
    (m : HeaderMapping base layout a s) (code : loaded headerImage (headerBase base) t)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) (required : RequiredRecord wire rows record key) :
    ∃ u v obs copy, ContentStep base layout a s t u v off wire rows obs copy ∧
      Stable a t v ∧ ScanState s v a off wire rows ∧ v.rip = base + 1084#64 ∧
      Unchanged t.mem v.mem (outputBase s) 3208 ∧ Unchanged t.mem v.mem (signaturePtr s) 64 ∧
      v.regs.rax = contentPtr s + BitVec.ofNat 64 (signedSize wire rows) ∧
      ∃ data, encode record.content = .ok data ∧
        readOctets v.mem (contentPtr s) (signedSize wire rows) = data.data.toList := by
  obtain ⟨setup, here, ready, mem⟩ := r.content_setup ctx img pc parsed shape
  obtain ⟨state, out, buf⟩ := r.content_frame ctx w mem
  have same : Stable a t (headerSetup t) := setup.keeps_unwritable
  have head := same.code (m.authority ctx.mapping.toClearRights) code
  obtain ⟨u, obs, call⟩ := m.invoke ctx (same.scan ctx img) state.regs here w ready head
  obtain ⟨after, kept, sig, pos, len⟩ := call.preserves state ctx w ready
  have stable := same.trans (call.stable w ctx.small)
  obtain ⟨v, copy, suffix, fixed, final, next, output, signature, endPtr, data⟩ :=
    after.suffix ctx (stable.scan ctx img) w parsed shape required call pos len
  exact ⟨u, v, obs, copy, ⟨setup, call, suffix, r, pc, state.regs, ready, edge_events state.regs here⟩, stable.trans fixed, final, next,
    out.trans (kept.trans output), (buf.subrange (by decide : 8 + 64 ≤ 480)).trans (sig.trans signature),
    endPtr, data⟩

end Discv5.ENRDecode.X86_64
