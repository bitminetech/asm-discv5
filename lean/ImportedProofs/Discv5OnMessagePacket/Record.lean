import ImportedProofs.Discv5OnMessagePacket.ScanFrame

namespace Discv5.OnMessagePacket

open SendWhoareyou (Challenge slot_size)
open SendMessage (Layout)
open Arm64 (Memory)
open EthLibPacket.Networking.Discv5 (maskingKey)

structure Recorded (read : Word → Byte) (base : Word) (c : Challenge) : Prop where
  sender : ∀ j : Fin 32, read (base + BitVec.ofNat 64 j.val) = (c.peer.get j).toBitVec
  address : ∀ j : Fin 32, read (base + 32 + BitVec.ofNat 64 j.val) =
    SendPacket.endpointBytes c.destination c.padding j
  wellFormed : c.destination.wellFormed
  body : ∀ k (h : k < c.slotData.length),
    read (base + 72 + BitVec.ofNat 64 k) = c.slotData[k].toBitVec

variable {i : Input} {l : Layout} {d : SendMessage.Input} {m n : Memory} {k : Nat}
variable {read : Word → Byte} {base : Word} {c : Challenge}

theorem Recorded.key (info : Recorded read base c) (j : Fin 16) :
    read (base + BitVec.ofNat 64 j.val) = (maskingKey c.peer)[j.val].toBitVec := by
  have hj := j.isLt
  simpa only [maskingKey,Vector.getElem_ofFn] using info.sender ⟨j.val,by omega⟩

theorem Recorded.iv (info : Recorded read base c) (j : Fin 16) :
    read (base + 72 + BitVec.ofNat 64 j.val) = c.iv[j.val].toBitVec := by
  have hj := j.isLt
  rw [info.body j.val (by rw [slot_size]; omega)]
  simp only [Challenge.slotData,List.getElem_append_left (by rw [Vector.length_toList]; exact hj :
    j.val < c.iv.toList.length),Vector.getElem_toList]

theorem Recorded.header (info : Recorded read base c) (j : Nat) (hj : j < c.headerBytes.length) :
    read (base + 88 + BitVec.ofNat 64 j) = c.headerBytes[j].toBitVec := by
  have fit : 16+j < c.slotData.length := by
    simp only [Challenge.slotData,List.length_append,Vector.length_toList]
    omega
  have eq := info.body (16+j) fit
  rw [BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_assoc base 72,
    show (72 : Word) + BitVec.ofNat 64 16 = 88 by decide] at eq
  simpa only [Challenge.slotData,List.getElem_append_right (by
    simp only [Vector.length_toList]; omega : c.iv.toList.length ≤ 16+j),
    Vector.length_toList,Nat.add_sub_cancel_left] using eq

/-- Only matching live entries need a previously published challenge body. -/
def Pending (l : Layout) (i : Input) (m : Memory) : Prop :=
  ∀ j < 32, Reusable (extend i.peer) (extend i.address) i.now (i.slots j) →
    Recorded m.read8 (challengeSlot l j).base (i.pending j)

theorem reuse_record (v : l.Valid d) (pending : Pending l i m)
    (hit : (probe i).selected = some k) (frame : ScanFrame l m n) :
    Recorded n.read8 (challengeSlot l k).base (i.pending k) := by
  obtain ⟨_,hk,live,_⟩ := reuse_path hit
  have old := pending k hk live
  have id := frame.slot v hk (off := 0) (len := 32) (by decide) (by decide) (.inl (by decide))
  have ep := frame.slot v hk (off := 32) (len := 32) (by decide) (by decide) (.inl (by decide))
  have body := frame.slot v hk (off := 72) (len := 63) (by decide) (by decide) (.inr (by decide))
  refine ⟨fun j => ?_,fun j => (ep.octet _ j.isLt).trans (old.address j),old.wellFormed,
    fun j hj => (body.octet j (by rw [slot_size] at hj; exact hj)).trans (old.body j hj)⟩
  have eq := id.octet _ j.isLt
  simp only [SendMessage.Layout.atOffset,BitVec.add_zero] at eq
  exact eq.trans (old.sender j)

def Issued (i : Input) (read : Word → Byte) (base : Word) : Prop :=
  let out := ChallengeNew.reference (mint i)
  (∀ j : Fin 32, read (base + BitVec.ofNat 64 j.val) = out.sender j) ∧
  (∀ j : Fin 32, read (base + 32 + BitVec.ofNat 64 j.val) = out.endpoint j) ∧
  (∀ j < out.clear.length, read (base + 72 + BitVec.ofNat 64 j) = out.clear[j]!)

theorem recorded_byte {xs : List UInt8} {f : Nat → Byte}
    (h : ∀ j < (xs.map UInt8.toBitVec).length, f j = (xs.map UInt8.toBitVec)[j]!)
    (j : Nat) (hj : j < xs.length) : f j = xs[j].toBitVec := by
  have inside : j < (xs.map UInt8.toBitVec).length := by rwa [List.length_map]
  rw [h j inside,getElem!_pos (xs.map UInt8.toBitVec) j inside,List.getElem_map]

theorem issued_record (valid : i.endpoint.wellFormed) (written : Issued i read base) :
    Recorded read base (fresh i) := by
  obtain ⟨sender,endpoint,body⟩ := written
  obtain ⟨peer,addr,_⟩ := fresh_fields i
  rw [peer] at sender
  rw [addr] at endpoint
  refine ⟨sender,endpoint,valid,?_⟩
  intro j hj
  rw [← fresh_clear] at body
  exact recorded_byte (f := fun j => read (base + 72 + BitVec.ofNat 64 j)) body j hj

end Discv5.OnMessagePacket
