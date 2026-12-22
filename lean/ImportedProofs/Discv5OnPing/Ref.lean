import ImportedProofs.Discv5Reply.Frame
import Reference.Discv5ReqidOut
import Proofs.Discv5RLPBytesEthLib
import Proofs.Discv5RLPBytes
import Proofs.Discv5RLPUIntEthLib

namespace Discv5.OnPing
open EthLib.Serialization.Rlp EthLib.Networking.Discv5
open MsgFinish (nativeBytes)
open SendMessage (Input Word)

abbrev Id := List (BitVec 8)

structure Request where
  id : Id
  sequence : Word
  source : SendPacket.Destination

def Request.address (r : Request) : Id :=
  match r.source.udp with
  | .ipv4 e _ => e.ip.toArray.toList.map UInt8.toBitVec
  | .ipv6 e _ => e.ip.toArray.toList.map UInt8.toBitVec

def Request.family (r : Request) : Word :=
  match r.source.udp with
  | .ipv4 .. => 4
  | .ipv6 .. => 6

def Request.port (r : Request) : UInt16 :=
  match r.source.udp with
  | .ipv4 _ p | .ipv6 _ p => p

def Request.portWord (r : Request) : Word := r.source.port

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
  cases r.source.udp <;> simp

theorem port_nat (r : Request) (typed : r.source.upper = 0) :
    r.portWord.toNat = r.port.toNat := by
  have eq : r.portWord = r.port.toBitVec.zeroExtend 64 := by
    unfold Request.portWord SendPacket.Destination.port Request.port
    rw [typed]
    cases r.source.udp with
    | ipv4 _ p | ipv6 _ p =>
      exact (BitVec.setWidth_eq_append (x := p.toBitVec) (w := 64) (by decide)).symm
  rw [eq]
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

/-- Datagram events carry a word. PONG serializes the entire word even
    when its value is outside the range of a UDP port. -/
def pongFields (r : Request) : List Item :=
  [.bytes (buffer r.id),.scalar r.sequence.toNat,.bytes (buffer r.address),.scalar r.portWord.toNat]

def encodedReply (r : Request) : Except RlpError ByteArray := do
  return ⟨#[2]⟩ ++ (← encode (.list (pongFields r)))

open MsgFinish in
theorem raw_body (r : Request) (payload : ByteArray)
    (encodedFields : joinEncodings (pongFields r) = .ok payload) (fits : payload.size < 2^64) :
    (encodedReply r).map nativeBytes = .ok (body 2 (nativeBytes payload)) := by
  have number : (BitVec.ofNat 64 payload.size).toNat = payload.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have byteCount : (nativeBytes payload).length = payload.size := by
    change (payload.data.toList.map UInt8.toBitVec).length = payload.data.size
    rw [List.length_map, Array.length_toList]
  have encodedHeader := Discv5.RLPHeader.lengthPrefix_ethlib .list (BitVec.ofNat 64 payload.size)
  rw [number] at encodedHeader
  cases headerResult : lengthPrefix .list payload.size with
  | error e =>
    rw [headerResult] at encodedHeader
    contradiction
  | ok prefixBytes =>
    have headerBytes : header (BitVec.ofNat 64 payload.size) = nativeBytes prefixBytes := by
      unfold header Discv5.RLPHeader.ethlibReference
      change (Discv5.RLPHeader.readEthLib (lengthPrefix .list (BitVec.ofNat 64 payload.size).toNat)).toOption.getD [] = _
      rw [number, headerResult]
      rfl
    unfold encodedReply
    rw [encode]
    simp only [encodedFields, headerResult, Except.bind, bind, pure, Except.map]
    rw [body, byteCount, headerBytes]
    simp [Except.pure, nativeBytes, ByteArray.data_append, Array.toList_append, List.map_append]

theorem fields (r : Request) (bound : r.id.length ≤ 8) :
    ∃ payload, joinEncodings (pongFields r) = .ok payload ∧
      (response r).payload = nativeBytes payload := by
  obtain ⟨a,ha,da⟩ := encode_bytes r.id (by omega)
  obtain ⟨b,hb,db⟩ := encode_word r.sequence
  obtain ⟨c,hc,dc⟩ := encode_bytes r.address (by rw [address_length]; split <;> decide)
  obtain ⟨d,hd,dd⟩ := encode_word r.portWord
  change ∃ payload, joinEncodings [.bytes (buffer r.id),.scalar r.sequence.toNat,
    .bytes (buffer r.address),.scalar r.portWord.toNat] = .ok payload ∧ _
  refine ⟨a ++ b ++ c ++ d,?_,?_⟩
  · simp only [joinEncodings,joinEncodingsFrom,ha,hb,hc,hd,bind,Except.bind]
  · change RLPBytes.reference r.id ++ RLPUInt.reference r.sequence ++ RLPBytes.reference r.address ++
      RLPUInt.reference r.portWord = _
    rw [← da,← db,← dc,← dd]
    simp only [nativeBytes,ByteArray.data_append,Array.toList_append,List.map_append]

structure Encoded (r : Request) (i : Input) : Prop where
  raw : (encodedReply r).map nativeBytes = .ok (nativeBytes i.plaintext)
  udp : r.source.upper = 0 →
    (message r).encode.map nativeBytes = .ok (nativeBytes i.plaintext)

theorem exact_message {r : Request} {i : Input} (bound : r.id.length ≤ 8)
    (body : Reply.Assembled (response r) i) : Encoded r i := by
  obtain ⟨b,f,d⟩ := fields r bound
  constructor
  · have fits := body.room.1
    rw [d,Reply.native_size] at fits
    rw [raw_body r b f fits,body.bytes,d]
    rfl
  · intro typed
    have eq : pongFields r = (message r).fields := by
      unfold pongFields
      rw [port_nat r typed]
      rfl
    rw [eq] at f
    exact body.ethlib _ _ f d rfl

end Discv5.OnPing
