import ImportedProofs.Discv5PacketEncode.Framing

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

variable {i : Input} {a : Authdata}

def Sealed (i : Input) (a : Authdata) (payload : ByteArray) : Prop :=
  match a with
  | .whoareyou .. => payload = .empty
  | _ => encryptMessage i.key i.nonce i.message (clear i a) = .ok payload

theorem sealed_payload (ok : prepare i = .ok a) :
    ∃ payload, Sealed i a payload ∧ payload.size = sealedLength i a := by
  obtain ⟨checked,limit,_⟩ := prepared ok
  have bound := (auth_agrees checked).2.2.2.2
  have header : (clear i a).size ≤ 470 := by rw [clear_length checked]; omega
  unfold totalLength at limit
  cases a with
  | whoareyou => exact ⟨.empty,rfl,rfl⟩
  | message | handshake =>
    simp only [sealedLength] at limit
    exact encrypt_size i.key i.nonce i.message _ (by omega) header

theorem assembled (ok : prepare i = .ok a) {payload : ByteArray}
    (encrypted : Sealed i a payload) (length : payload.size = sealedLength i a) :
    reference i = .ok ⟨clear i a,wire i a payload⟩ := by
  obtain ⟨checked,limit,_⟩ := prepared ok
  have encoded := encoding checked limit length
  have ad : (⟨i.iv,⟨i.nonce,a⟩,.empty⟩ : Packet).messageAd = .ok (clear i a) := clear_agrees checked
  unfold reference
  rw [ok]
  cases a with
  | whoareyou =>
    change payload = ByteArray.empty at encrypted
    subst payload
    simp only [bind,Except.bind,ad,encoded,Except.mapError,pure,Except.pure]
  | message | handshake =>
    simp only [Sealed] at encrypted
    simp only [bind,Except.bind,ad,Except.mapError,sealPacket,encrypted,encoded,pure,Except.pure]

theorem success (ok : prepare i = .ok a) :
    ∃ payload, Sealed i a payload ∧ payload.size = sealedLength i a ∧
      reference i = .ok ⟨clear i a,wire i a payload⟩ ∧
      (wire i a payload).size = totalLength i a ∧
      (wire i a payload).size ≤ 1280 ∧ 24 + (wire i a payload).size ≤ i.capacity := by
  obtain ⟨payload,sealedOk,len⟩ := sealed_payload ok
  obtain ⟨checked,limit,space⟩ := prepared ok
  have eq := wire_length checked payload len
  exact ⟨payload,sealedOk,len,assembled ok sealedOk len,eq,eq ▸ limit,by rw [eq]; exact space⟩

theorem failure {err : Error} (h : prepare i = .error err) :
    reference i = .error err := by
  unfold reference
  rw [h]
  rfl

end Discv5.PacketEncode
