import ImportedProofs.Discv5Reply.Frame
import Reference.Discv5ReqidOut
import Proofs.Discv5RLPBytesEthLib
import Proofs.Discv5RLPBytes
import Proofs.Discv5RLPUIntEthLib

namespace Discv5.OnPing
open EthLib.Serialization.Rlp EthLib.Networking.Discv5
open MsgFinish (nativeBytes)
open SendMessage (Input Word)
open ShellSockaddr (UDPEndpoint)

abbrev Id := List (BitVec 8)

structure Request where
  id : Id
  sequence : Word
  source : UDPEndpoint

def Request.address (r : Request) : Id :=
  match r.source with
  | .ipv4 e _ => e.ip.toArray.toList.map UInt8.toBitVec
  | .ipv6 e _ => e.ip.toArray.toList.map UInt8.toBitVec

def Request.family (r : Request) : Word :=
  match r.source with
  | .ipv4 .. => 4
  | .ipv6 .. => 6

def Request.port (r : Request) : UInt16 :=
  match r.source with
  | .ipv4 _ p | .ipv6 _ p => p

def Request.portWord (r : Request) : Word := r.port.toBitVec.zeroExtend 64

def Request.idBytes (r : Request) := ReqidOut.reference r.id
def Request.seqBytes (r : Request) := RLPUInt.reference r.sequence
def Request.ipBytes (r : Request) := RLPBytes.reference r.address
def Request.portBytes (r : Request) := RLPUInt.reference r.portWord

def buffer (bytes : Id) : ByteArray := ⟨(bytes.map UInt8.ofBitVec).toArray⟩

def message (r : Request) : Message :=
  .pong (buffer r.id) (UInt64.ofBitVec r.sequence) (buffer r.address) r.port

def response (r : Request) : Reply.Request :=
  ⟨2,r.idBytes ++ r.seqBytes ++ r.ipBytes ++ r.portBytes⟩

theorem address_length (r : Request) :
    r.address.length = if r.family = 4#64 then 4 else 16 := by
  unfold Request.address Request.family
  cases r.source <;> simp

theorem port_nat (r : Request) : r.portWord.toNat = r.port.toNat := by
  change (r.port.toBitVec.zeroExtend 64).toNat = r.port.toBitVec.toNat
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := r.port.toBitVec.isLt; omega)]

theorem encode_bytes (a : Id) (fits : a.length < 2^64) :
    ∃ b, encode (.bytes (buffer a)) = .ok b ∧ nativeBytes b = RLPBytes.reference a := by
  have h := RLPBytes.ethlib_equivalent a fits
  change (encode (.bytes (buffer a))).map nativeBytes = .ok _ at h
  cases e : encode (.bytes (buffer a)) with
  | error err => rw [e] at h; contradiction
  | ok out => rw [e] at h; exact ⟨out,rfl,Except.ok.inj h⟩

theorem encode_word (a : Word) :
    ∃ b, encode (.scalar a.toNat) = .ok b ∧ nativeBytes b = RLPUInt.reference a := by
  have h := RLPUInt.encode_scalar_ethlib a
  unfold RLPHeader.readEthLib at h
  cases e : encode (.scalar a.toNat) with
  | error err => rw [e] at h; contradiction
  | ok out => rw [e] at h; exact ⟨out,rfl,Except.ok.inj h⟩

theorem fields (r : Request) (bound : r.id.length ≤ 8) :
    ∃ payload, joinEncodings (message r).fields = .ok payload ∧
      (response r).payload = nativeBytes payload := by
  obtain ⟨a,ha,da⟩ := encode_bytes r.id (by omega)
  obtain ⟨b,hb,db⟩ := encode_word r.sequence
  obtain ⟨c,hc,dc⟩ := encode_bytes r.address (by rw [address_length]; split <;> decide)
  obtain ⟨d,hd,dd⟩ := encode_word r.portWord
  rw [port_nat] at hd
  change ∃ payload, joinEncodings [.bytes (buffer r.id),.scalar r.sequence.toNat,
    .bytes (buffer r.address),.scalar r.port.toNat] = .ok payload ∧ _
  refine ⟨a ++ b ++ c ++ d,?_,?_⟩
  · simp only [joinEncodings,joinEncodingsFrom,ha,hb,hc,hd,bind,Except.bind]
  · change RLPBytes.reference r.id ++ RLPUInt.reference r.sequence ++ RLPBytes.reference r.address ++
      RLPUInt.reference r.portWord = _
    rw [← da,← db,← dc,← dd]
    simp only [nativeBytes,ByteArray.data_append,Array.toList_append,List.map_append]

theorem exact_message {r : Request} {i : Input} (bound : r.id.length ≤ 8)
    (body : Reply.Assembled (response r) i) :
    (message r).encode.map nativeBytes = .ok (nativeBytes i.plaintext) := by
  obtain ⟨b,f,d⟩ := fields r bound
  exact body.ethlib _ _ f d rfl

end Discv5.OnPing
