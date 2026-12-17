import ImportedProofs.Discv5Reply.Frame
import Reference.Discv5ReqidOut
import Proofs.Discv5RLPBytesEthLib
import Proofs.Discv5RLPBytes
import Proofs.Discv5RLPUIntEthLib

namespace Discv5.NodesSend
open EthLib.Serialization.Rlp EthLib.Networking.Discv5
open MsgFinish (nativeBytes)
open SendMessage (Input Word)
open ShellSockaddr (UDPEndpoint)

abbrev Id := List (BitVec 8)

structure Record where
  selector : Word
  item : Item
  encoded : ByteArray

def Record.bytes (rec : Record) := nativeBytes rec.encoded

def Record.Canonical (rec : Record) :=
  encode rec.item = .ok rec.encoded ∧ rec.bytes.length ≤ 300

structure Request where
  id : Id
  source : UDPEndpoint
  start : Nat
  total : Word
  records : List Record

def Request.idBytes (r : Request) := ReqidOut.reference r.id
def Request.totalBytes (r : Request) := RLPUInt.reference r.total
def Request.body (r : Request) := r.records.flatMap Record.bytes
def Request.size (r : Request) := BitVec.ofNat 64 r.body.length
def Request.header (r : Request) := RLPHeader.reference r.size 192
def Request.first (r : Request) := r.idBytes ++ r.totalBytes ++ r.header

def buffer (bytes : Id) : ByteArray := ⟨(bytes.map UInt8.ofBitVec).toArray⟩

def message (r : Request) : Message :=
  .nodes (buffer r.id) (UInt64.ofBitVec r.total) (r.records.map Record.item)

def response (r : Request) : Reply.Request := ⟨4, r.first ++ r.body⟩

structure Valid (r : Request) : Prop where
  idSize : r.id.length ≤ 8
  canonical : ∀ rec ∈ r.records, rec.Canonical
  capacity : r.body.length ≤ 1000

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

private theorem joined (xs : List Record) (valid : ∀ rec ∈ xs, rec.Canonical) :
    ∃ out, joinEncodings (xs.map Record.item) = .ok out ∧
      nativeBytes out = xs.flatMap Record.bytes := by
  have tail (ys : List Record) (ok : ∀ rec ∈ ys, rec.Canonical) (acc : ByteArray) :
      ∃ out, joinEncodingsFrom (ys.map Record.item) acc = .ok out ∧
        nativeBytes out = nativeBytes acc ++ ys.flatMap Record.bytes := by
    induction ys generalizing acc with
    | nil => exact ⟨acc,rfl,(List.append_nil _).symm⟩
    | cons y ys ih =>
      obtain ⟨out,enc,bytes⟩ := ih (fun x h => ok x (List.mem_cons_of_mem y h)) (acc ++ y.encoded)
      refine ⟨out,?_,?_⟩
      · simp only [List.map_cons,joinEncodingsFrom,(ok y (by simp)).1,bind,Except.bind]
        exact enc
      · rw [bytes]
        simp only [Record.bytes,nativeBytes,ByteArray.data_append,Array.toList_append,
          List.map_append,List.flatMap_cons,List.append_assoc]
  cases xs with
  | nil => exact ⟨.empty,rfl,rfl⟩
  | cons x xs =>
    obtain ⟨out,enc,bytes⟩ := tail xs (fun y h => valid y (List.mem_cons_of_mem x h)) x.encoded
    refine ⟨out,?_,bytes⟩
    simp only [List.map_cons,joinEncodings,(valid x (by simp)).1,bind,Except.bind]
    exact enc

theorem list_bytes {r : Request} (h : Valid r) :
    ∃ out, encode (.list (r.records.map Record.item)) = .ok out ∧
      nativeBytes out = r.header ++ r.body := by
  obtain ⟨b,enc,data⟩ := joined r.records h.canonical
  have len : (nativeBytes b).length = b.size := by
    change (b.data.toList.map UInt8.toBitVec).length = b.data.size
    rw [List.length_map,Array.length_toList]
  have count : r.size.toNat = b.size := by
    change (BitVec.ofNat 64 r.body.length).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := h.capacity; omega),← len,data]
    rfl
  have header := RLPHeader.lengthPrefix_ethlib .list r.size
  rw [count] at header
  cases result : lengthPrefix .list b.size with
  | error err => rw [result] at header; contradiction
  | ok prefixBytes =>
    rw [result] at header
    have bytes : nativeBytes prefixBytes = r.header := Except.ok.inj header
    refine ⟨prefixBytes ++ b,?_,?_⟩
    · rw [encode,enc]
      simp only [bind,Except.bind,result,pure,Except.pure]
    · rw [← bytes]
      change nativeBytes _ = _ ++ r.records.flatMap Record.bytes
      rw [← data]
      simp only [nativeBytes,ByteArray.data_append,Array.toList_append,List.map_append]

theorem fields (r : Request) (valid : Valid r) :
    ∃ payload, joinEncodings (message r).fields = .ok payload ∧
      (response r).payload = nativeBytes payload := by
  obtain ⟨a,ha,da⟩ := encode_bytes r.id (by have := valid.idSize; omega)
  obtain ⟨b,hb,db⟩ := encode_word r.total
  obtain ⟨c,hc,dc⟩ := list_bytes valid
  change ∃ payload, joinEncodings [.bytes (buffer r.id),.scalar r.total.toNat,
    .list ((r.records.map Record.item).map id)] = .ok payload ∧ _
  rw [List.map_id]
  refine ⟨a ++ b ++ c,?_,?_⟩
  · simp only [joinEncodings,joinEncodingsFrom,ha,hb,hc,bind,Except.bind]
  · change RLPBytes.reference r.id ++ RLPUInt.reference r.total ++ r.header ++ r.body = _
    rw [← da,← db,List.append_assoc _ r.header,← dc]
    simp only [nativeBytes,ByteArray.data_append,Array.toList_append,List.map_append]

theorem exact_message {r : Request} {i : Input} (bound : Valid r)
    (body : Reply.Assembled (response r) i) :
    (message r).encode.map nativeBytes = .ok (nativeBytes i.plaintext) := by
  obtain ⟨b,f,d⟩ := fields r bound
  exact body.ethlib _ _ f d rfl

end Discv5.NodesSend
