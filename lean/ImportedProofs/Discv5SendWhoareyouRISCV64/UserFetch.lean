import ImportedProofs.Discv5SendWhoareyouRISCV64.UserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserSHAPath
import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRCtrDecode
import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRExpandDecode
import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRCtrxorDecode
import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTREncrypt4Decode
import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRBitsliceDecode
import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRSboxDecode
import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRMixDecode

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded ctr_chunks_packed ctr_site_valid decodeChunk)
open Crypto.Keccak256 (DecodedBytes decodeSequence decodedBytes instructionAt)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.ARM64.Imported (address_reconstruct)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

theorem ctr_user_certificates (m : RegisterMachine) (r : CtrRoutine) (i : Nat)
    (profile : UserDecodeProfile m) (inside : i < r.bytes.length) :
    ChunkImageDecodeAt aesInstruction decodeChunk r.bytes m i := by
  cases r
  case wrapper =>
    apply aes128ctrctrDecodeAtStarts m profile
    rw [← Option.some.inj aes128ctrctrDecodeStartsComplete]
    exact List.mem_range.mpr inside
  case expand =>
    apply aes128ctrexpandDecodeAtStarts m profile
    rw [← Option.some.inj aes128ctrexpandDecodeStartsComplete]
    exact List.mem_range.mpr inside
  case xor =>
    apply aes128ctrctrxorDecodeAtStarts m profile
    rw [← Option.some.inj aes128ctrctrxorDecodeStartsComplete]
    exact List.mem_range.mpr inside
  case encrypt =>
    apply aes128ctrencrypt4DecodeAtStarts m profile
    rw [← Option.some.inj aes128ctrencrypt4DecodeStartsComplete]
    exact List.mem_range.mpr inside
  case bitslice =>
    apply aes128ctrbitsliceDecodeAtStarts m profile
    rw [← Option.some.inj aes128ctrbitsliceDecodeStartsComplete]
    exact List.mem_range.mpr inside
  case sbox =>
    apply aes128ctrsboxDecodeAtStarts m profile
    rw [← Option.some.inj aes128ctrsboxDecodeStartsComplete]
    exact List.mem_range.mpr inside
  case mix =>
    apply aes128ctrmixDecodeAtStarts m profile
    rw [← Option.some.inj aes128ctrmixDecodeStartsComplete]
    exact List.mem_range.mpr inside

private theorem ctrDecodedSite {r : CtrRoutine} {off : Nat} {op : Crypto.AES128CTR.RISCV64.Op}
    (decoded : r.decode off = some op) :
    Nonempty (DecodedBytes decodeChunk Crypto.AES128CTR.RISCV64.Op.width r.bytes 0 off op) := by
  unfold CtrRoutine.decode instructionAt at decoded
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, op) :=
    Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  exact decodedBytes scanned present

theorem ctr_decoded_width {r : CtrRoutine} {off : Nat} {op : Crypto.AES128CTR.RISCV64.Op}
    (decoded : r.decode off = some op) : 2 ≤ op.width := by
  obtain ⟨site⟩ := ctrDecodedSite decoded
  have member : site.bytes ∈ r.bytes := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  rw [← site.size]
  have packed := ctr_chunks_packed r _ member
  unfold ChunkPacked at packed
  split at packed <;> omega

theorem ctr_fetched_in_user_mode {layout : TranslatedMemory} {base : Addr} {s : CPU}
    {m : RegisterMachine} {r : CtrRoutine} {op : Crypto.AES128CTR.RISCV64.Op}
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetchAuthority : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (code : CtrCodeLoaded base s.mem)
    (decoded : r.decode (s.pc - r.address base).toNat = some op)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ Fetched m op.width ast ∧
      aesInstruction (op.width, ast) = some op ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨site⟩ := ctrDecodedSite decoded
  have member : site.bytes ∈ r.bytes := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have valid := ctr_site_valid member site.decoded
  have atPC : s.pc = r.address base + BitVec.ofNat 64 (s.pc - r.address base).toNat :=
    (address_reconstruct (r.address base) s.pc).symm
  have idxBound := (DecodedBytes.live_chunk site (code.bytes r)).1
  have certificate := ctr_user_certificates m r _ profile idxBound
  obtain ⟨ast, decode, projection⟩ :=
    certified_packed_chunk_fetched site (code.bytes r) atPC (ctr_chunks_packed r _ member) certificate
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetch := fetchVirtual layout m s view compressed fetchAuthority (halfwordAddress s.pc even) executable
  obtain ⟨out, retired, state, stable, framed, effects⟩ :=
    aesProjected view even valid nextProfile data (List.all_eq_true.mp allowed) projection
  exact ⟨ast, out, stepScalar_of_fetch fetch decode compressed retired,
    ⟨_, fetch, decode⟩, projection, state, stable, framed, effects⟩

end Discv5.SendWhoareyou.RISCV64
