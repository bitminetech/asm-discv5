import ImportedProofs.Discv5PacketEncode.Admission

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Reference (ByteList aes128Ctr aes128CtrRequired gcmAE gcmRequired)
open Crypto.Baseline (Region Address)

def plainList (i : Input) (a : Authdata) : ByteList := ⟨520,24,plainHeader i a⟩
def maskList (i : Input) (a : Authdata) : ByteList := ⟨520,24,maskedHeader i a⟩
def aadList (i : Input) (a : Authdata) : ByteList := ⟨536,24,clear i a⟩
def cipherList (i : Input) (a : Authdata) : ByteList := ⟨1304,24,payload i a⟩
def wireList (l : Layout) (i : Input) (a : Authdata) : ByteList :=
  ⟨l.packet.bytes,24,resultBytes i a⟩

structure Buffers (l : Layout) (i : Input) (a : Authdata) : Prop where
  aad : (aadList i a).WellFormed
  plain : (plainList i a).WellFormed
  mask : (maskList i a).WellFormed
  cipher : (cipherList i a).WellFormed
  wire : (wireList l i a).WellFormed
  ctrRoom : aes128CtrRequired (plainList i a) ≤ 520
  gcmRoom : i.flag ≠ 1 → gcmRequired (l.messageList i) ≤ 1304
  ctrCall : aes128Ctr (maskingKey i.destination) i.iv (plainList i a) 520 = (0,some (maskList i a))
  gcmCall : i.flag ≠ 1 → gcmAE i.key i.nonce (l.messageList i) (aadList i a) 1304 =
    (0,some (cipherList i a))
  noGcm : i.flag = 1 → (payload i a).size = 0
  clearLen : (clear i a).size = 16 + (plainHeader i a).size
  equalLen : (maskedHeader i a).size = (plainHeader i a).size
  wireLen : (resultBytes i a).size = (clear i a).size + (payload i a).size
  shortBound : (clear i a).size ≤ 470
  wireBound : (resultBytes i a).size ≤ 1280

variable {i : Input} {l : Layout} {a : Authdata}

private theorem list_fits {n : Nat} {bytes : ByteArray} (room : 24 + bytes.size ≤ n) :
    ByteList.WellFormed ⟨n,24,bytes⟩ := by
  unfold ByteList.WellFormed
  dsimp only
  omega

theorem buffer_sizes (v : l.Valid i) (ok : prepare i = .ok a) : Buffers l i a := by
  obtain ⟨checked,limit,cap⟩ := prepared ok
  obtain ⟨_,wire,mask⟩ := native_reference ok
  obtain ⟨room,ad,body,_⟩ := staging ok
  have plain : (plainHeader i a).size = (headerBytes i a).length := by
    simp [plainHeader,ByteArray.size]
  have same : (maskedHeader i a).size = (plainHeader i a).size := by
    rw [plain,header_length checked,mask]
  have skip : i.flag = 1 → a = .whoareyou i.identityNonce i.sequence := by
    intro one
    simpa [authdata,one] using checked.symm
  have len : i.flag ≠ 1 → sealedLength i a = i.message.size + 16 := by
    intro ne
    unfold authdata at checked
    simp only [ne,if_false] at checked
    split at checked
    · cases checked; rfl
    split at checked
    · cases checked; rfl
    contradiction
  rw [v.capacity] at cap
  refine ⟨list_fits ad,list_fits ?_,list_fits ?_,list_fits ?_,list_fits ?_,?_,?_,
    mask_call ok,fun used => seal_call ok used _ _,?_,?_,same,?_,?_,?_⟩
  · rwa [plain]
  · rwa [same,plain]
  · rwa [payload_size]
  · rwa [wire]
  · change 24 + (plainHeader i a).size ≤ 520
    rwa [plain]
  · intro used
    change 24 + i.message.size + 16 ≤ 1304
    rw [len used] at body
    omega
  · intro who
    rw [payload_size,skip who]
    rfl
  · rw [clear_length checked,plain,header_length checked]
    omega
  · rw [wire,clear_length checked,payload_size]
    rfl
  · rw [clear_length checked]
    have := (auth_agrees checked).2.2.2.2
    omega
  · rwa [wire]

/-- The packet result fits even when the requested capacity is not a full
    1304 bytes. The success path does not use that sufficient bound as a premise. -/
theorem write_buffers (v : l.Valid i) {n total : Nat}
    (write : l.statusChoice i = .write n total) :
    ∃ a, prepare i = .ok a ∧ Buffers l i a ∧ n = (clear i a).size ∧
      total = (resultBytes i a).size ∧ l.expected i = .ok ⟨clear i a,resultBytes i a⟩ := by
  have correct := v.check
  rw [write] at correct
  obtain ⟨a,prepareOk,h,t,expected,_⟩ := correct
  exact ⟨a,prepareOk,buffer_sizes v prepareOk,h,t,expected⟩

end Discv5.PacketEncode
