import ImportedProofs.Discv5OnPong.Move

namespace Discv5.OnPong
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

open LookupAdvance (Unchanged lookupArea)
open RequestEnd (nodeAreaAt node_inside)

variable {code : Address → Prop}

variable {obs : Observation}

structure Located (l : Layout) (a : Query) (obs : Observation) (m : Memory) : Prop where
  valid : observation a = some obs
  size : obs.bytes.length = 4 ∨ obs.bytes.length = 16
  live : ipRoot l a ≠ 0#64
  inside : Within ⟨addr l m (ipRoot l a),obs.bytes.length⟩ l.scratch
  bytes : readBytes m (addr l m (ipRoot l a)) obs.bytes.length = obs.bytes

theorem locate (h : Decoded m l a) (v : l.Valid d) (ok : Suitable l a m)
    {port : Word} (scalar : number a 3 = some port) (short : port.toNat < 65536) :
    Located l a ⟨payload l m (ipRoot l a),port⟩ m := by
  obtain ⟨hit,area,size⟩ := h.usable v ok
  refine ⟨?_,size,ok.1,?_,?_⟩
  · simp only [observation,hit,scalar,bind,Option.bind,if_pos short]
  · simp only [payload,readBytes_length]
    exact area
  · simp only [payload,readBytes_length]

theorem Located.keep (h : Located l a obs m) (v : l.Valid d) (dec : Decoded m l a)
    (stable : SameBytes m n l.scratch) : Located l a obs n := by
  have field := stable.inside (dec.field_in (r := 2) v h.live)
  have equal : addr l n (ipRoot l a) = addr l m (ipRoot l a) := by
    unfold addr start ipRoot
    rw [field.word 8 (by simp)]
  refine ⟨h.valid,h.size,h.live,equal.symm ▸ h.inside,?_⟩
  rw [equal]
  apply Eq.trans _ h.bytes
  apply List.ext_getElem
  · simp [readBytes_length]
  intro j hj _
  rw [readBytes_length] at hj
  rw [Reply.read_index _ _ _ _ hj,Reply.read_index _ _ _ _ hj]
  exact (stable.inside h.inside).octet j hj

theorem Addressed.move (h : Addressed l d obs m n) (loc : Located l a obs n) :
    Move l d 32 (addr l n (ipRoot l a)) obs.bytes.length := by
  have size := loc.size
  exact ⟨h.changed.room,by omega,by omega,loc.inside⟩

theorem Addressed.copied (h : Addressed l d obs m n) (v : l.Valid d)
    (loc : Located l a obs n) (empty : EmptyIP l d n) (edit : Edit l d 32 obs.bytes.length n t)
    (out : ∀ j < obs.bytes.length, t.read8 (baseAt l d (32+j)) =
      n.read8 (addr l n (ipRoot l a)+BitVec.ofNat 64 j)) :
    Filled l d obs m t := by
  apply h.fill v empty edit
  intro j hj
  rw [out j hj,← Reply.read_index _ _ _ _ hj]
  exact List.getElem_of_eq loc.bytes (by rwa [readBytes_length])

theorem Filled.move (h : Filled l d obs m n) (v : l.Valid d) :
    Move l d 48 (l.scratch.base+176) 32 :=
  ⟨h.changed.room,by decide,by decide,scratch_sender v⟩

theorem Filled.copied (h : Filled l d obs m n) (old : Supplied l i d m)
    (valid : observation i.query = some obs) (size : obs.bytes.length ≤ 16)
    (edit : Edit l d 48 32 n t) (out : ∀ j < 32, t.read8 (baseAt l d (48+j)) =
      n.read8 (l.scratch.base+176+BitVec.ofNat 64 j)) :
    Publication l i d m t := by
  have sender := input_id ((h.changed.scratch old.valid).inside (scratch_sender old.valid)) old.sender
  exact h.commit old.valid size edit (fun j hj => (out j hj).trans (sender j hj)) valid

end Discv5.OnPong
