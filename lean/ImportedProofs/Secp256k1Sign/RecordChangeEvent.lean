import ImportedProofs.Secp256k1Sign.RecordChangeOriginal
import Proofs.Discv5SetEndpointABI

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)
open Discv5.SetEndpoint (abiIPv4Entries abiIPv6Entries abi_ipv4_ethlib abi_ipv6_ethlib)

set_option maxHeartbeats 2500000
set_option maxRecDepth 32000

def ipField (read : ReadByte) (a : Address) (n : Nat) : Vector UInt8 n :=
  Vector.ofFn (fun i => UInt8.ofBitVec (read (a + 16#64 + BitVec.ofNat 64 i.val)))

structure EntryFields (read : ReadByte) (a keySize valueSize : Address) (e : EntrySet.Entry) : Prop where
  keyLength : keySize.toNat = e.key.length
  valueLength : valueSize.toNat = e.value.length
  key : field read (a+24) e.key.length = e.key
  value : field read (a+48) e.value.length = e.value

inductive EndpointFields (read : ReadByte) (a family port : Address) : Request → Prop
  | ipv4 (f : family = 4#64) (fits : port.toNat < 65536) :
      EndpointFields read a family port (.ipv4 (ipField read a 4) (UInt16.ofNat port.toNat))
  | ipv6 (f : family = 6#64) (fits : port.toNat < 65536) :
      EndpointFields read a family port (.ipv6 (ipField read a 16) (UInt16.ofNat port.toNat))

/-- The step validator has checked the event tag, the application key,
    the lengths, and the endpoint family and port. Event padding is free. -/
inductive EventData (read : ReadByte) (word : Address → Address) (a : Address) : Request → Prop
  | entry {e} (tag : word (a+8) = 5#64) (valid : (Request.entry e).Valid)
      (fields : EntryFields read a (word (a+16)) (word (a+40)) e) :
      EventData read word a (.entry e)
  | endpoint {req} (tag : word (a+8) = 4#64)
      (fields : EndpointFields read (a+16) (word (a+16+8#64)) (word (a+16)) req) :
      EventData read word a req

variable {read other : ReadByte} {a family port k v : Address} {req : Request}
    {e : EntrySet.Entry} {word : Address → Address}

theorem EventData.valid (h : EventData read word a req) : req.Valid := by
  cases h with
  | entry _ valid _ => exact valid
  | endpoint _ fields => cases fields <;> trivial

theorem EventData.tag (h : EventData read word a req) :
    req.setter = if word (a+8) = 4#64 then .endpoint else .entry := by
  cases h with
  | entry tag _ _ => rw [tag]; rfl
  | endpoint tag fields => rw [tag]; cases fields <;> rfl

theorem EntryFields.item (h : EntryFields read a k v e) :
    (⟨field read (a+24) k.toNat,field read (a+48) v.toNat⟩ : EntrySet.Entry) = e := by
  rw [h.keyLength,h.valueLength,h.key,h.value]

theorem EndpointFields.writes (h : EndpointFields read a family port req) :
    (if family = 4#64 then abiIPv4Entries (ipField read a 4) port
     else if family = 6#64 then abiIPv6Entries (ipField read a 16) port else []) = req.writes := by
  cases h with
  | ipv4 tag fits => rw [if_pos tag,abi_ipv4_ethlib _ _ fits];rfl
  | ipv6 tag fits =>
    rw [if_neg (by rw [tag];decide),if_pos tag,abi_ipv6_ethlib _ _ fits];rfl

def EventFrame (read other : ReadByte) (a : Address) (n : Nat) :=
  ∀ j < n, other (a + BitVec.ofNat 64 j) = read (a + BitVec.ofNat 64 j)

theorem EntryFields.move (h : EntryFields read a k v e) (valid : e.Valid)
    (frame : EventFrame read other a (48 + e.value.length)) : EntryFields other a k v e := by
  have shift (i n : Nat) (fits : i+n ≤ 48 + e.value.length) :
      field other (a + BitVec.ofNat 64 i) n = field read (a + BitVec.ofNat 64 i) n := by
    unfold field
    apply List.map_congr_left
    intro j mem
    have := List.mem_range.mp mem
    rw [BitVec.add_assoc,← BitVec.ofNat_add,frame _ (by omega)]
  have small : e.key.length ≤ 16 := valid.2.1
  exact ⟨h.keyLength,h.valueLength,(shift 24 _ (by omega)).trans h.key,
    (shift 48 _ (by omega)).trans h.value⟩

theorem EndpointFields.move (h : EndpointFields read (a+16) family port req)
    (frame : EventFrame read other a 48) : EndpointFields other (a+16) family port req := by
  have shift (n : Nat) (small : n ≤ 16) :
      ipField read (a+16) n = ipField other (a+16) n := by
    apply Vector.ext
    intro i hi
    simp only [ipField,Vector.getElem_ofFn]
    have addr : a + 16 + 16#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (32+i) := by
      rw [BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_assoc a 16];rfl
    rw [addr,frame _ (by omega)]
  cases h with
  | ipv4 tag fits => rw [shift 4 (by decide)]; exact .ipv4 tag fits
  | ipv6 tag fits => rw [shift 16 (by decide)]; exact .ipv6 tag fits

theorem EventFrame.word_at {m : Arm64.Memory} {w : Address}
    (same : EventFrame m.read8 other a 48) (i : Nat) (fits : i+8 ≤ 48)
    (wordBytes : ∀ j < 8, other (a + BitVec.ofNat 64 i + BitVec.ofNat 64 j) = Action.littleByte w j) :
    w = m.read64 (a + BitVec.ofNat 64 i) := by
  have bytes (j : Fin 8) : m.read8 (a + BitVec.ofNat 64 i + BitVec.ofNat 64 j.val) =
      w.extractLsb' (8*j.val) 8 := by
    have h := wordBytes j j.isLt
    rw [BitVec.add_assoc,← BitVec.ofNat_add,same _ (by omega)] at h
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h
  symm
  unfold Arm64.Memory.read64
  rw [bytes ⟨0,by decide⟩, bytes ⟨1,by decide⟩, bytes ⟨2,by decide⟩, bytes ⟨3,by decide⟩,
      bytes ⟨4,by decide⟩, bytes ⟨5,by decide⟩, bytes ⟨6,by decide⟩, bytes ⟨7,by decide⟩]
  exact Discv5.Bucket.ARM64.packed_wordBytes _

end Discv5.RecordBuild.Change
