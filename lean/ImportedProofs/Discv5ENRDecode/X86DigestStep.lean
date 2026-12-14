import ImportedProofs.Discv5ENRDecode.X86DigestFrame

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

open Discv5.Hash.X86_64 (wrapperBytes shaBytes keccakBytes originalInput writableStack digestOutput callerLink)
variable {sha keccak ptr dst : Val} {sw kw : UInt32} {n : Nat} {child : Authority} {trace : List Event}

open EthLib.Networking.Enr (Enr)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (memoryBytes32)
variable {record : Enr} {key : ByteArray} {initial : Mem} {capacity : Nat} {bytes : List UInt8}

theorem ScanState.digest {data : ByteArray} (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 1084#64) (w : WorkBuffer base a s off wire)
    (h : DigestContext base sha keccak sw kw a s off wire)
    (resident : HashResident (hashBase base) sha keccak sw kw t)
    (endPtr : t.regs.rax = contentPtr s + BitVec.ofNat 64 (signedSize wire rows))
    (payload : readOctets t.mem (contentPtr s) (signedSize wire rows) = data.data.toList) :
    ∃ u trace, DigestStep base layout sha keccak sw kw a s t u wire rows trace ∧
      Stable a t u ∧ ScanState s u a off wire rows ∧ u.rip = base + 1111#64 ∧
      Unchanged t.mem u.mem (outputBase s) 3208 ∧ Unchanged t.mem u.mem (signaturePtr s) 64 ∧
      memoryBytes32 (byteView u.mem) (digestPtr s) = (keccak256 data).map UInt8.toBitVec := by
  obtain ⟨setup, state, here, b⟩ := r.digest_setup ctx img pc endPtr
  have same : Stable a t (digestSetup t) := setup.keeps_unwritable
  have bound := signed_bound (rows := rows) ctx.small
  obtain ⟨u, trace, call⟩ := b.call state.regs ctx (same.scan ctx img) here h.mapping
    (h.placement _ bound) (same.hash h.mapping resident) (by omega) (.inr rfl)
  obtain ⟨after, out, sig⟩ := call.digest_frame state ctx w h bound
  refine ⟨u, trace, ⟨setup, call, trace1084 r.regs.live rfl pc, edge_events state.regs here⟩, same.trans call.stable, after, call.pc, out, sig, ?_⟩
  have before := w.link_frame state.regs ctx.mapping.toClearRights .digest
  have keep := before.subrange (j := 72) (len := signedSize wire rows) (by omega)
  exact call.run.keccak_result b (keep.octets.trans payload)

end Discv5.ENRDecode.X86_64
