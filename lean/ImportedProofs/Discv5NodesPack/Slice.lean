import ImportedProofs.Discv5NodesPack.Message

namespace Discv5.NodesPack
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {m n : Memory}

open NodesSend (Request selectorAt Parsed Record)

variable {r : Request}

theorem slice_source {g : Request} (s : NodesSend.Source m l r)
    {pre post : List Record} (splitAt : pre ++ g.records ++ post = r.records)
    (start : g.start = r.start + pre.length) : NodesSend.Source m l g := by
  have len := congrArg List.length splitAt
  simp only [List.length_append] at len
  have bound := s.range
  unfold Request.stop at bound
  refine ⟨by unfold Request.stop; omega,?_,?_⟩
  · intro j hj
    have h := s.selected (pre.length+j) (by omega)
    rw [start,Nat.add_assoc]
    apply h.trans
    congr 1
    have eq : ∀ (xs : List Record) (h : pre.length+j < xs.length),
        pre ++ g.records ++ post = xs → xs[pre.length+j] = g.records[j] := by
      rintro _ _ rfl
      rw [List.getElem_append_left (by rw [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      simp
    exact eq _ _ splitAt
  · intro x hx
    apply s.records
    rw [← splitAt]
    exact List.mem_append_left _ (List.mem_append_right _ hx)

theorem packet_source (s : NodesSend.Source m l r) : NodesSend.Source m l (packet r) :=
  slice_source (pre := []) (post := (rest r).records) s (split_packet r) rfl

theorem rest_source (s : NodesSend.Source m l r) : NodesSend.Source m l (rest r) :=
  slice_source (pre := (packet r).records) (post := []) s
    (by rw [List.append_nil,split_packet]) rfl

structure Data (m : Memory) (l : Layout) (i : Input) (r : Request) : Prop where
  ready : Ready r
  source : NodesSend.Source m l r
  parsed : Parsed m l r
  before : Reply.Before m l i
  slots : ∀ x ∈ r.records, Independent l x

theorem Data.rest (d : Data m l i r) : Data m l i (NodesPack.rest r) := by
  refine ⟨rest_ready d.ready,rest_source d.source,⟨d.parsed.size,d.parsed.bytes⟩,d.before,?_⟩
  intro x hx
  apply d.slots
  rw [← split_packet r]
  exact List.mem_append_right _ hx

theorem Data.send (d : Data m l i r) (v : l.Valid i) (origin : l.origin = .reply)
    (offset : l.messageOffset = 24) (out : Functional l (prepare i (packet r)) m n)
    (same : Stable l m n) :
    Data n l (after (prepare i (packet r))) r := by
  have ok := valid_prepare v offset (packet_valid d.ready)
  exact ⟨d.ready,source_after ok d.ready d.source d.slots out same,same.parsed v d.ready d.parsed,
    before_after ok origin (before_prepare d.before _) out (same.prefixBytes v),d.slots⟩

end Discv5.NodesPack
