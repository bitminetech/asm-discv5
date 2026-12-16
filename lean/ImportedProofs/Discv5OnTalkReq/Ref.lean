import ImportedProofs.Discv5Reply.Frame
import Reference.Discv5ReqidOut
import Proofs.Discv5RLPBytesEthLib
import Proofs.Discv5RLPBytes

namespace Discv5.OnTalkReq
open EthLib.Serialization.Rlp EthLib.Networking.Discv5
open MsgFinish (nativeBytes)
open SendMessage (Input)

abbrev Id := List (BitVec 8)

def message (id : Id) : Message :=
  .talkresp ⟨(id.map UInt8.ofBitVec).toArray⟩ .empty

def response (id : Id) : Reply.Request := ⟨6,ReqidOut.reference id ++ [128]⟩

theorem length (id : Id) :
    (response id).payload.length = (ReqidOut.reference id).length + 1 := by
  simp [response]

theorem fields (id : Id) (bound : id.length ≤ 8) :
    ∃ payload, joinEncodings (message id).fields = .ok payload ∧
      (response id).payload = nativeBytes payload := by
  have h := RLPBytes.ethlib_equivalent id (by omega)
  unfold RLPBytes.ethlibEncode at h
  let a : ByteArray := ⟨(id.map UInt8.ofBitVec).toArray⟩
  change (encodeBytes a).map nativeBytes = .ok _ at h
  change ∃ payload, joinEncodings [.bytes a,.bytes .empty] = .ok payload ∧ _
  cases e : encodeBytes a with
  | error err => rw [e] at h; contradiction
  | ok out =>
    rw [e] at h
    have bytes : nativeBytes out = ReqidOut.reference id := Except.ok.inj h
    have enc : encode (.bytes a) = .ok out := e
    have empty : encode (.bytes .empty) = .ok ⟨#[128]⟩ := by decide +kernel
    refine ⟨out ++ (⟨#[128]⟩ : ByteArray),?_,?_⟩
    · simp only [joinEncodings,joinEncodingsFrom,enc,empty,bind,Except.bind]
    · change ReqidOut.reference id ++ [128] = _
      rw [← bytes]
      simp only [nativeBytes,ByteArray.data_append,Array.toList_append,List.map_append]
      rfl

theorem exact_message {id : Id} {i : Input} (bound : id.length ≤ 8)
    (body : Reply.Assembled (response id) i) :
    (message id).encode.map nativeBytes = .ok (nativeBytes i.plaintext) := by
  obtain ⟨b,f,d⟩ := fields id bound
  exact body.ethlib _ _ f d rfl

end Discv5.OnTalkReq
