import ImportedProofs.Discv5OnFindNode.Decoded

namespace Discv5.OnFindNode
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open SendMessage (Within offset_within offsets_apart offset_nat workPrefix)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open NodesSend (selectorAt)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {q : Word} {k j : Nat}

open Reference.MsgField (EncodedTail recordAddress)
open Copy.ARM64 (readBytes readBytes_length)

variable {a : Query} {x : Item}

theorem Describes.no_wrap (h : Describes l m q x) (v : l.Valid d) (short : Short m q) :
    l.scratch.base.toNat + 9408 + (start m q).toNat + (width m q).toNat ≤ 2^64 := by
  have := h.extent short
  have := scratch_size v
  omega

theorem bytes_eq (l : Layout) (m : Memory) (q : Word) :
    addr l m q = l.scratch.base + BitVec.ofNat 64 (9408+(start m q).toNat) := by
  rw [addr,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]

theorem Describes.bytes_in (h : Describes l m q x) (v : l.Valid d) (short : Short m q) :
    Within ⟨addr l m q,(width m q).toNat⟩ l.scratch := by
  have fit := h.extent short
  rw [bytes_eq]
  exact offset_within v.scratch.1 (off := 9408+(start m q).toNat) (by have := v.room; omega) short.2.2

theorem Describes.payload_same (h : Describes l m q x) (v : l.Valid d)
    (stable : Preserved l m n) (same : SameBytes m n ⟨q,32⟩) (short : Short m q) :
    payload l n q = payload l m q := by
  have off : start n q = start m q := same.word 8 (by simp)
  have size : width n q = width m q := same.word 16 (by simp)
  have fit := h.extent short
  have data := stable.work v (off := 9408+(start m q).toNat) (size := (width m q).toNat)
    (by have := v.room; omega) short.2.2 (.inl (by omega))
  unfold payload addr
  rw [size,off]
  change readBytes n (addr l m q) _ = readBytes m (addr l m q) _
  rw [bytes_eq]
  apply List.ext_getElem
  · rw [readBytes_length,readBytes_length]
  intro j hj _
  rw [readBytes_length] at hj
  rw [Reply.read_index _ _ _ _ hj,Reply.read_index _ _ _ _ hj]
  exact data.octet j hj

theorem Describes.keep (h : Describes l m q x) (v : l.Valid d)
    (stable : Preserved l m n) (same : SameBytes m n ⟨q,32⟩) : Describes l n q x := by
  have kind : n.read64 q = m.read64 q := same.first (by simp)
  have off : start n q = start m q := same.word 8 (by simp)
  have size : width n q = width m q := same.word 16 (by simp)
  have short : Short n q → Short m q := by rw [Short,kind,size]; exact id
  refine ⟨kind.trans h.kind,fun hit => size.trans (h.size (kind.symm.trans hit)),?_,?_⟩
  · intro small
    rw [off,size]
    exact h.extent (short small)
  · intro small
    exact (h.payload_same v stable same (short small)).trans (h.bytes (short small))

theorem Describes.result (h : Describes l m q x) (small : (describe x).payload.length ≤ 1280)
    (present : q ≠ 0#64) :
    ItemUInt.ethlibReference (if q = 0#64 then none else
      some ⟨m.read64 q,width m q,payload l m q⟩) = scalar x := by
  rw [if_neg present,scalar]
  by_cases isBytes : m.read64 q = 1#64
  · have size := h.size isBytes
    by_cases large : 8 < (width m q).toNat
    · simp [ItemUInt.ethlibReference,bind,Option.bind,← size,large]
    have data : payload l m q = (describe x).payload := by
      by_cases pos : 0 < (width m q).toNat
      · exact h.bytes ⟨isBytes,Nat.le_of_not_gt large,pos⟩
      have zero : (width m q).toNat = 0 := by omega
      have empty : payload l m q = [] := List.length_eq_zero_iff.mp (by
        rw [payload,readBytes_length,zero])
      rw [empty]
      cases x with
      | list xs => rfl
      | bytes b =>
        change width m q = BitVec.ofNat 64 (MsgFinish.nativeBytes b).length at size
        change (MsgFinish.nativeBytes b).length ≤ 1280 at small
        rw [size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at zero
        exact (List.length_eq_zero_iff.mp zero).symm
    rw [h.kind,size,data]
  · have bad : (describe x).kind ≠ 1#64 := fun ok => isBytes (h.kind.trans ok)
    simp [ItemUInt.ethlibReference,bind,Option.bind,isBytes,bad]

end Discv5.OnFindNode
