import ImportedProofs.Discv5OnPong.Transport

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

open SendMessage (queueUsed queueRecord)

def reserved (d : SendMessage.Input) : Action.Reservation := ⟨24+d.used,80,d.used+80,4⟩

def slot (l : Layout) (d : SendMessage.Input) := queueRecord l d 80

structure Changed (l : Layout) (d : SendMessage.Input) (m n : Memory) : Prop where
  room : 80 ≤ d.capacity - 24 - d.used
  used : n.read64 (l.actions.base+16) = BitVec.ofNat 64 (d.used+80)
  untouched : ∀ q, Reply.Data l q → ¬ (queueUsed l).Contains q → ¬ (slot l d).Contains q →
    n.read8 q = m.read8 q

theorem slot_in (v : l.Valid d) (room : 80 ≤ d.capacity - 24 - d.used) :
    Within (slot l d) l.actions ∧ (queueUsed l).Disjoint (slot l d) := by
  have size := v.queue
  have fit : 24+d.used+80 ≤ l.actions.bytes := by omega
  exact ⟨offset_within v.actions.1 fit (by decide),offsets_apart v.actions.1
    (by omega) fit (by decide) (by decide)⟩

theorem Changed.outside (h : Changed l d m n) (v : l.Valid d) (data : Reply.Data l q)
    (miss : ¬ l.actions.Contains q) : n.read8 q = m.read8 q :=
  h.untouched q data (fun hit => miss ((SendMessage.queue_used_region v).2.2 q hit))
    (fun hit => miss ((slot_in v h.room).1.2 q hit))

theorem Changed.state (h : Changed l d m n) (v : l.Valid d) : SameBytes m n l.stateArea :=
  ⟨v.state.1, fun q hit => h.outside v (.inl hit) (fun bad => v.stateActions q ⟨hit,bad⟩)⟩

theorem Changed.scratch (h : Changed l d m n) (v : l.Valid d) : SameBytes m n l.scratch :=
  ⟨v.scratch.1, fun q hit => h.outside v (.inr (.inl hit)) (fun bad => v.scratchActions q ⟨hit,bad⟩)⟩

theorem Changed.header (h : Changed l d m n) (v : l.Valid d) :
    SameBytes m n ⟨l.actions.base,16⟩ := by
  have size := v.queue
  have room := h.room
  have bound : 0+16 ≤ l.actions.bytes := by omega
  have hdr := offset_within v.actions.1 bound (by decide)
  have apart : (atOffset l.actions 0 16).Disjoint (queueUsed l) :=
    offsets_apart v.actions.1 (by omega) (by omega) (by decide) (by decide)
  have endSlot : (atOffset l.actions 0 16).Disjoint (slot l d) :=
    offsets_apart v.actions.1 (by omega) (by omega) (by decide) (by decide)
  have zero : (⟨l.actions.base,16⟩ : Region) = atOffset l.actions 0 16 := by simp [atOffset]
  rw [zero]
  exact ⟨hdr.1,fun q hit => h.untouched q (.inr (.inr (hdr.2 q hit)))
    (fun bad => apart q ⟨hit,bad⟩) (fun bad => endSlot q ⟨hit,bad⟩)⟩

theorem Changed.update (h : Changed l d m n) (old : Supplied l i d m)
    {o : Observation} (seen : observation i.query = some o) :
    Supplied l i (after i d) n := by
  have eq : after i d = {d with used := d.used+80} := by
    simp [after,publish,seen,bind,Option.bind,Action.reference_fits h.room]
  have v := old.valid
  have stable := h.scratch v
  have state := h.state v
  have head := h.header v
  have core : Core n l (after i d) := by
    rw [eq]
    exact (transport v stable state).core v old.data _ (head.first (by simp)) (head.word 8 (by simp)) h.used
  have room := v.room
  have arg (off : Nat) (fit : off+32 ≤ l.scratch.bytes) :=
    stable.inside (offset_within v.scratch.1 fit (by decide : 0 < 32))
  have bytes := stable.inside (offset_within v.scratch.1 (off := 64) (n := 8) (by omega) (by decide))
  refine ⟨valid_after v i,core,old.decoded.keep v stable,routing_after (old.routing.keep v state),
    (congrArg BitVec.toNat (stable.word 72 (by omega))).trans old.size,old.bounded,?_,
    input_id (arg 176 (by omega)) old.sender,input_id (arg 32 (by omega)) old.source⟩
  intro full
  apply Eq.trans _ (old.id full)
  unfold readId
  apply congrArg (List.map UInt8.ofBitVec)
  apply List.ext_getElem
  · rw [readBytes_length,readBytes_length]
  intro j hj _
  rw [readBytes_length] at hj
  rw [Reply.read_index _ _ _ _ hj,Reply.read_index _ _ _ _ hj]
  exact bytes.octet j hj

end Discv5.OnPong
