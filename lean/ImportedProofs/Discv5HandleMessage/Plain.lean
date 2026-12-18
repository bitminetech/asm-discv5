import ImportedProofs.Discv5HandleMessage.Preserve

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open MsgFinish (nativeBytes)

set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}
  {x : Item} {xs : List Item}

variable {plaintext : ByteArray} {offset : Nat} {tag : UInt8}

theorem encoded_iff {p : Word} :
    BytesAt m.read8 p offset body ↔
      readBytes m (p + BitVec.ofNat 64 offset) body.size = nativeBytes body := by
  constructor
  · intro h
    apply List.ext_getElem
    · rw [readBytes_length,native_size]
    intro i hi _
    rw [readBytes_length] at hi
    rw [get_read _ _ _ hi,BitVec.add_assoc,← BitVec.ofNat_add]
    simp only [nativeBytes,List.getElem_map,Array.getElem_toList]
    exact h ⟨i,hi⟩
  · intro h i
    have atByte := get_read (m := m) (p + BitVec.ofNat 64 offset) body.size i.val i.isLt
    rw [BitVec.ofNat_add,← BitVec.add_assoc,← atByte]
    simp only [h,nativeBytes,List.getElem_map,Array.getElem_toList]
    rfl

def inputStart (l : Layout) (offset : Nat) := l.plaintext.base + BitVec.ofNat 64 offset

structure Incoming (l : Layout) (m : Memory) (plaintext : ByteArray) (offset : Nat) : Prop where
  list : ByteListAt m.read8 l.plaintext offset plaintext

namespace Incoming

variable (h : Incoming l m plaintext offset)
include h

theorem bounds :
    24 ≤ offset ∧ offset + plaintext.size ≤ 1304 ∧ plaintext.size ≤ 1280 := by
  have low := h.list.1.2.1
  have fit : offset + 1 * plaintext.size ≤ 1304 := h.list.1.2.2.2.1
  omega

theorem header :
    m.read64 (l.plaintext.base + 16#64) = BitVec.ofNat 64 plaintext.size ∧
    m.read64 (l.plaintext.base + 8#64) = BitVec.ofNat 64 offset :=
  ⟨read_word_at h.list.1.2.2.2.2.2,read_word_at h.list.1.2.2.2.2.1⟩

theorem short_iff : (m.read64 (l.plaintext.base + 16#64)).toNat < 2 ↔ plaintext.size < 2 := by
  have := h.bounds
  rw [h.header.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem unpack (split : plaintext.data.toList = tag :: body.data.toList) :
    m.read8 (inputStart l offset) = tag.toBitVec ∧
    readBytes m (inputStart l offset + 1#64) body.size = nativeBytes body ∧
    plaintext.size = body.size + 1 := by
  have len := congrArg List.length split
  simp only [Array.length_toList,List.length_cons] at len
  change plaintext.size = body.size+1 at len
  have bytes := encoded_iff.mp h.list.2
  rw [len,nativeBytes,split,List.map_cons] at bytes
  exact ⟨(List.cons.inj bytes).1,(List.cons.inj bytes).2,len⟩

theorem classify_input :
    (plaintext.size < 2 ∧ reference plaintext.data.toList = .short) ∨
    ∃ (tag : UInt8) (body : ByteArray), plaintext.data.toList = tag :: body.data.toList ∧
      RLPDecode.Site.admits .message body ∧
      reference plaintext.data.toList = inspect tag body := by
  have len : plaintext.data.toList.length = plaintext.size := Array.length_toList
  have := h.bounds
  by_cases small : plaintext.size < 2
  · exact .inl ⟨small,short (by omega)⟩
  right
  cases parts : plaintext.data.toList with
  | nil => rw [parts,List.length_nil] at len; omega
  | cons tag xs =>
    cases xs with
    | nil => rw [parts,List.length_cons,List.length_nil] at len; omega
    | cons b rest =>
      let bytes : ByteArray := ⟨(b :: rest).toArray⟩
      have split : plaintext.data.toList = tag :: bytes.data.toList := by simp [parts,bytes]
      have width := (h.unpack split).2.2
      refine ⟨tag,bytes,by simp [bytes],?_,rfl⟩
      change 0 < bytes.size ∧ bytes.size ≤ 1279
      omega

end Incoming
end Discv5.HandleMessage
