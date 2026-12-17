import ImportedProofs.Discv5OnNodes.Flags

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open Arm64 (Memory)
open OnAddNode (Reader)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged lookupArea lookup_inside)
open NodesRecord (lookupAt peerCount)
open OnPong (reserve borrow Bounds)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n : Memory}
  {r s : Reader} {x : Item} {j : Nat} {code : Word → Prop} {action : Option EmitFound.Record}

theorem Stable.routing (h : Stable (visitLayout l i j x) m n)
    (v : l.Valid d) (layout : (visitLayout l i j x).Valid)
    (old : Routing l i m) : Routing l i n := by
  have slot (k : Nat) (hk : k < 32) : SameBytes m n (record l k) :=
    h.part v layout (by decide) (.inr (by omega))
  refine ⟨fun k hk => OnPong.row_same (old.slots k hk) (slot k hk),?_,old.valid,
    fun k => (h.flag v layout k).trans (old.flags k)⟩
  intro k hk
  have detail := old.details k hk
  have kept := slot k hk
  exact ⟨(kept.octet 126 (by change 126 < 152; decide)).trans detail.purpose,
    (kept.octet 127 (by change 127 < 152; decide)).trans detail.index,
    (kept.octet 137 (by change 137 < 152; decide)).trans detail.seen,
    (kept.octet 138 (by change 138 < 152; decide)).trans detail.total⟩

theorem active_keep (small : ∀ k, selected i = some k → k < 4)
    (before : Views r m) (after : Views s n) (limit : BoundedRow l i m)
    (same : ∀ k, SameBytes m n (lookupArea l k)) :
    activeRow s l i = activeRow r l i := by
  unfold activeRow
  cases pick : selected i with
  | none => rfl
  | some k =>
    let idx : Fin 4 := ⟨k,small _ pick⟩
    have addr : lookupAddr l i = (lookupArea l idx).base := by rw [lookupAddr,pick];rfl
    have sub := same idx
    have equal : s.Same r (lookupAddr l i) 1848 := by
      rw [addr]
      apply NodesRecord.same_region (region := native (lookupArea l idx)) sub.valid
      intro a hit
      rw [before.byte,after.byte]
      exact sub.2 a hit
    have room : peerCount r (lookupAddr l i) ≤ 16 := by
      rw [peerCount,before.word]
      exact limit _ pick
    have head : s.Same r (lookupAddr l i) 32 := fun i hi => equal i (by omega)
    simp only [Option.map_some,lookupAt,head.node,(equal.slice 40 8 (by decide)).word,
      NodesRecord.peers_preserved (equal.slice 48 1800 (by decide)) room]

structure Loop (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Word → Prop) (r : Reader) (m : Memory) : Prop where
  selected : Selected i
  geom : ShapeFits l i
  space : Space l d (reserve l code)
  core : Core m l d
  routing : Routing l i m
  sources : Sources l i m
  views : Views r m
  good : UsableLookup (activeRow r l i)
  clock : d.now = i.now

theorem Loop.keep (h : Loop l i d code r m) (views : Views s n) (same : Unchanged l m n) :
    Loop l i d code s n := by
  have v := h.space.valid
  have stable := OnPong.unchanged_scratch same v
  have room := v.room
  have pre : SendMessage.Within (SendMessage.workPrefix l) l.scratch :=
    SendMessage.offset_within v.scratch.1 (by omega) (by decide)
  have protectedData : Protected l m n :=
    ⟨stable.inside pre,⟨v.actions.1,fun q b => same q (.inr (.inr b))⟩,
      fun q b _ _ => same q (.inl b)⟩
  refine ⟨h.selected,h.geom,h.space,protectedData.core v h.core,h.routing.keep v (same.state v),
    h.sources.keep h.geom v h.selected h.routing same,views,?_,h.clock⟩
  rw [active_keep (fun _ pick => (h.selected.lookup_valid h.routing pick).1) h.views views h.sources.limit
    (fun k => (same.state v).inside (lookup_inside v k))]
  exact h.good

theorem Loop.next (h : Loop l i d code r m) (views : Views s n) (hit : Child i.query j x)
    (post : VisitPost l i d code j x action m n)
    (good : UsableLookup (activeRow s l i)) :
    Loop l i (withUsed d (nextUsed d.used action)) code s n := by
  obtain ⟨valid,core,sources⟩ := post.follows h.space.valid h.core h.geom h.sources hit
  exact ⟨h.selected,h.geom,{h.space with valid := valid},core,
    post.same.routing h.space.valid (h.geom _ _ hit) h.routing,sources,views,good,h.clock⟩

end Discv5.OnNodes
