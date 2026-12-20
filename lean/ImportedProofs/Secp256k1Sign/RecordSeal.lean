import ImportedProofs.Secp256k1Sign.RecordSignature

namespace Discv5.RecordBuild
open Discv5.Baseline (Address)
open Arm64 (Memory)
open Discv5.Imported.Secp256k1Sign.Supplier (Writes remap)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {state work : Address} {x : Input} {sig : ByteArray} {m t : Memory}

theorem Buffer.in_work {a b : Address} {bytes : Bytes} (buf : Buffer m a bytes)
    (start : Nat) (offset : a = b + BitVec.ofNat 64 start) (room : start + bytes.length ≤ 2112)
    (same : ∀ i < 2112, t.cells (b + BitVec.ofNat 64 i) = m.cells (b + BitVec.ofNat 64 i)) :
    Buffer t a bytes := by
  apply buf.keep
  intro i hi
  rw [offset,BitVec.add_assoc,← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.read8_of_cell _ (same _ (by omega))

theorem SigInput.keep (pos : SigInput work x sig m)
    (same : ∀ i < 2112, t.cells (work + BitVec.ofNat 64 i) = m.cells (work + BitVec.ofNat 64 i)) :
    SigInput work x sig t := by
  have size : (unpack sig).length = 64 := by simpa [unpack] using pos.length
  have early := pos.fits
  have bound := (Envelope.record.bounds early).2.2.1
  exact ⟨early,pos.length,pos.signedBytes.in_work 1712 rfl (by omega) same,
    pos.prior.in_work 0 (by simp) (by omega) same,pos.header.in_work 1808 rfl (by omega) same⟩

theorem Envelope.Written.signature (head : Envelope.Written .record state work x m t)
    (fits : (payload x).length ≤ 233) (len : sig.size = 64)
    (buf : Buffer m (work+1712) (unpack sig)) :
    SigInput work x sig t := by
  have size : (unpack sig).length = 64 := by simpa [unpack] using len
  refine ⟨fits,len,?_,head.prior,head.encoded⟩
  rw [head.effect]
  apply buf.keep
  intro i hi
  apply Crypto.ARM64.Imported.read8_of_cell
  apply Copy.ARM64.writeBytes_outside
  rintro ⟨j,hj,eq⟩
  have bound := (Envelope.record.bounds fits).2.2.1
  change work + 1712#64 + _ = work + 1808#64 + _ at eq
  rw [BitVec.add_assoc,BitVec.add_assoc,show 1712#64 = BitVec.ofNat 64 1712 from rfl,
    show 1808#64 = BitVec.ofNat 64 1808 from rfl,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
  have diff : BitVec.ofNat 64 (1712+i) = BitVec.ofNat 64 (1808+j) := by bv_omega
  have equal := congrArg BitVec.toNat diff
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 1712+i < 2^64),
    Nat.mod_eq_of_lt (by omega : 1808+j < 2^64)] at equal
  omega

theorem signed_extent (fits : (payload x).length ≤ 233) (len : sig.size = 64) :
    (signed x (unpack sig)).length =
      (Envelope.record.bytes (payload x).length).length + 66 + (payload x).length ∧
    (signed x (unpack sig)).length ≤ 302 := by
  have size : (unpack sig).length = 64 := by simpa [unpack] using len
  have eq := (Envelope.record.split (x := x) (sig := unpack sig) (fun _ => size)).1
  change signed x (unpack sig) = _ at eq
  have bound := (Envelope.record.bounds fits).2.2.1
  rw [eq,Envelope.front,List.length_append,List.length_append,signature_size _ size]
  omega

end Discv5.RecordBuild
