import ImportedProofs.Discv5OnFindNode.Nodes
import ImportedProofs.Discv5NodesPack.Order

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

open NodesSend (Parsed Borrow)
open NodesPack (InputAt Unchanged)

structure Supplied (l : Layout) (i : Input) (d : SendMessage.Input) (m : Memory) : Prop where
  valid : l.Valid d
  well : WellFormed l i
  decoded : Decoded m l i.query
  routing : Routing l i m
  destination : d.destination = i.source
  before : Reply.Before m l d
  parsed : Parsed m l (measure l i)
  borrow : ∀ x, Recognized i x → Borrow l m (record l i x)

theorem Supplied.keep (h : Supplied l i d m) (stable : Preserved l m n) : Supplied l i d n := by
  have v := h.valid
  have same := stable.reply v
  refine ⟨v,h.well,h.decoded.keep v stable,h.routing.keep v same.state,h.destination,
    OnTalkReq.before v h.before same,⟨?_,?_⟩,
    fun x ok => (h.borrow x ok).keep v (h.well.records x ok) same.state⟩
  · have eq := (SendMessage.work_field same.work (k := 72) (by decide)).first (Nat.le_refl 8)
    exact (congrArg BitVec.toNat eq).trans h.parsed.size
  · apply Eq.trans _ h.parsed.bytes
    apply List.ext_getElem
    · rw [Copy.ARM64.readBytes_length,Copy.ARM64.readBytes_length]
    intro j hj _
    rw [Copy.ARM64.readBytes_length] at hj
    rw [Reply.read_index _ _ _ _ hj,Reply.read_index _ _ _ _ hj]
    have hit := SendMessage.work_field same.work (k := 64) (len := 8) (by decide)
    exact hit.octet j (by change j < i.id.length at hj; have := h.well.id; change j < 8; omega)

theorem Supplied.pack (h : Supplied l i d m) (ys : List Selector)
    (ok : selected i = some ys) (cells : Choices l m ys) (total : Word) :
    InputAt l (request l i total) d m := by
  have readyNow := ready h.well total
  have recs : (request l i total).records = ys.map (record l i) := by
    rw [request,ok]
    rfl
  have member (x : Selector) (mem : x ∈ ys) : Recognized i x :=
    recognized i (by rw [ok]; exact mem)
  refine ⟨⟨readyNow,⟨readyNow.count,?_,?_⟩,⟨h.parsed.size,h.parsed.bytes⟩,h.before,?_⟩,
    h.valid,h.destination⟩
  · intro j hj
    have start : (request l i total).start + j = j := Nat.zero_add j
    rw [start]
    simp only [recs,List.length_map,List.getElem_map] at hj ⊢
    exact cells j hj
  · intro x hx
    rw [recs] at hx
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hx
    exact h.borrow y (member y mem)
  · intro x hx
    rw [recs] at hx
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hx
    exact independent h.valid (member y mem)

theorem count_to_send (data : InputAt l (measure l i) d m) (same : Unchanged l m n) :
    InputAt l (response l i) d n := by
  have next := data.transfer same
  have a := next.data
  exact ⟨⟨⟨a.ready.count,a.ready.idSize,a.ready.canonical⟩,
    ⟨a.source.range,a.source.selected,a.source.records⟩,
    ⟨a.parsed.size,a.parsed.bytes⟩,a.before,a.slots⟩,next.valid,next.dest⟩

theorem unchanged_preserved (h : Unchanged l m n) : Preserved l m n :=
  fun q hit _ => h q hit

def dispatch (l : Layout) (i : Input) (d : SendMessage.Input) :=
  match selected i with
  | none => []
  | some _ => NodesPack.orders 1 (response l i) d

def Outcome (l : Layout) (i : Input) (d : SendMessage.Input) (m n : Memory) :=
  match selected i with
  | none => Preserved l m n
  | some ys => ∃ t, Preserved l m t ∧ Choices l t ys ∧
    NodesPack.Settlement l (NodesPack.orders 1 (response l i) d) t n

theorem rejected (bad : selected i = none) (same : Preserved l m n) :
    Outcome l i d m n := by rw [Outcome,bad]; exact same

theorem sent {ys : List Selector} (ok : selected i = some ys) (kept : Preserved l m n)
    (cells : Choices l n ys) (done : NodesPack.Settlement l (NodesPack.orders 1 (response l i) d) n t) :
    Outcome l i d m t := by
  rw [Outcome,ok]
  exact ⟨n,kept,cells,done⟩

theorem Outcome.finish (h : Outcome l i d m n) (last : Unchanged l n t) :
    Outcome l i d m t := by
  have extend {xs} {a b : Memory} (chain : NodesPack.Settlement l xs a b)
      (same : Unchanged l b t) : NodesPack.Settlement l xs a t := by
    induction chain with
    | done first => exact .done (first.trans same)
    | next first enc out acc _ ih => exact .next first enc out acc (ih same)
  unfold Outcome at *
  cases eq : selected i with
  | none => rw [eq] at h; exact Preserved.trans h (unchanged_preserved last)
  | some ys =>
    rw [eq] at h
    obtain ⟨u,kept,cells,chain⟩ := h
    exact ⟨u,kept,cells,extend chain last⟩

end Discv5.OnFindNode
