import ImportedProofs.Discv5OnNodes.Track

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000




open OnAddNode (Reader)
open Arm64 (Memory)
open LookupAdvance (Unchanged lookup_inside)
open NodesRecord (inputAt lookupView Request)
open PacketEncode (SameBytes)
open SendMessage.Layout (atOffset)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Word → Prop}
    {m n t : Memory} {a r s : Reader} {j u : Nat} {x : Item}


theorem Trail.begin (v : l.Valid d) (sel : Selected i)
    (init : Supplied l i d m) (w : Views r n)
    (same : Unchanged l m n) :
    Trail l i m n (start i.query) r d.used := by
  refine ⟨.initial v sel same,.begin same,?_,?_⟩
  · intro a view _
    rw [tableBefore,prefix_begin,List.foldl_nil]
    exact routing_agreement (view.snapshot w v init.data same)
  intro a view src
  have data := init.keep same
  have rows := active_keep (fun _ pick => (sel.lookup_valid init.routing pick).1)
    view w src.limit (fun k => (same.state v).inside (lookup_inside v k))
  have node := view.self_unchanged w init.data data.data
    ((same.state v).inside (SendMessage.offset_within v.state.1
      (by change 72+32 ≤ 245392; decide) (by decide)))
  have used : (a.word (l.actions.base+16)).toNat = d.used :=
    view.used v init.data i 0 (.list [])
  constructor <;> simp only [accumulated,prefix_begin,List.foldl_nil,seed,rows,node,used]

theorem Trail.compare (h : Trail l i m n j r d.used) (loop : Loop l i d code r n)
    (hit : Child i.query j x) (view : Views a m) (src : Sources l i m)
    {q : Request} (req : q = sought r n l i) :
    RecordAgreement (inputAt (visitLayout l i j x) r q)
      (accumulated (seed l i a m) i.query j) := by
  have order := h.tracks a view src
  have preserved := h.source.sought_eq (loop.geom _ _ hit) view loop.views src loop.sources
  refine ⟨order.node,?_,order.rows,order.capacity,
    (loop.views.used loop.space.valid loop.core i j x).trans order.used⟩
  rw [accumulated_request]
  exact req.trans preserved

theorem Trail.next (h : Trail l i m n j r d.used) (loop : Loop l i d code r n)
    (hit : Child i.query j x) (w : Views s t)
    {q : Request} (req : q = sought r n l i)
    {result : NodesRecord.Result}
    (step : result = NodesRecord.reference ENRDecode.decompressKey ENRDecode.verifySignature
      (inputAt (visitLayout l i j x) r q) x)
    (post : VisitPost l i d code j x result.action n t)
    (lookup : (activeRow s l i).map lookupView = result.lookup.map lookupView)
    (applied : RoutingAgreement (s.table l.scratch.base)
      (applyItem q (r.table l.scratch.base) x))
    (staging : StageStep l i j x n t) :
    Trail l i m t (j+subtreeRecords x) s (nextUsed d.used result.action) := by
  have v := loop.space.valid
  have geom := loop.geom _ _ hit
  obtain ⟨_,data,_⟩ := post.follows v loop.core loop.geom loop.sources hit
  have node := loop.views.self_unchanged w loop.core data
    (post.same.part v geom (by decide) (.inl (by decide)))
  refine ⟨h.source.visit geom post.same,h.staging.next hit staging,?_,?_⟩
  · intro a view src
    have prior := h.routing a view src
    have request := h.source.sought_eq geom view loop.views src loop.sources
    rw [req,request] at applied
    rw [tableBefore,hit.prefix,List.foldl_append]
    exact applied.trans (prior.apply_item _ _)
  intro a view src
  have old := h.tracks a view src
  have agree := h.compare loop hit view src req
  have out := agree.step ENRDecode.decompressKey ENRDecode.verifySignature x
  rw [step] at lookup ⊢
  constructor
  · rw [hit.accumulate]
    exact node.trans old.node
  · rw [hit.accumulate]
    exact (key_transport lookup).trans out.keys
  · rw [hit.accumulate]
    exact old.capacity
  · rw [hit.accumulate,consider,out.action,old.used]

end Discv5.OnNodes
