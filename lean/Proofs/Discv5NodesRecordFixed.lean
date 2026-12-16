import Proofs.Discv5NodesRecordInitial

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Reader Inside window_base)

def FixedByte (l : Layout) (a : Address) : Prop :=
  l.context.Contains a ∨ l.stateRegion.Contains a ∨ l.actions.Contains a

variable {l : Layout} {m n : Reader} {q : Request} {a : Address}

theorem FixedByte.data (h : FixedByte l a) (v : l.Valid) : DataByte l a :=
  h.elim (fun ctx => .inl ((Layout.context_inside v).2 a ctx)) Or.inr

theorem FixedByte.scratch (h : FixedByte l a) (v : l.Valid) {r : Region}
    (inside : Inside r l.workspace) (out : l.context.Disjoint r) : ¬r.Contains a := by
  intro hit
  rcases h with c|s|u
  · exact out a c hit
  · exact v.stateWorkspace a s (inside.2 a hit)
  · exact v.workspaceActions a (inside.2 a hit) u

theorem FixedByte.record (h : FixedByte l a) (v : l.Valid) : ¬l.record.Contains a :=
  h.scratch v (Layout.record_inside v) (Layout.partition v).2.2.1

theorem FixedByte.decoder (h : FixedByte l a) (v : l.Valid) : ¬l.decoder.Contains a :=
  h.scratch v (Layout.decoder_inside v) (Layout.partition v).2.2.2.2.1

theorem FixedByte.output (h : FixedByte l a) (v : l.Valid) : ¬l.output.Contains a :=
  h.scratch v (Layout.output_inside v) (Layout.partition v).1

theorem FixedByte.view (h : FixedByte l a) (v : l.Valid) : ¬l.view.Contains a :=
  h.scratch v (Layout.view_inside v) (Layout.partition v).2.2.2.1

theorem FixedByte.field (h : FixedByte l a) (v : l.Valid) (f : Field) : ¬(f.dest l).Contains a :=
  fun hit => h.view v ((f.dest_inside v).2 a hit)

theorem FixedByte.endpoint (h : FixedByte l a) (v : l.Valid) : ¬l.endpointBuffer.Contains a :=
  fun hit => h.view v ((Layout.endpoint v).2 a hit)

theorem Unchanged.request (same : Unchanged l m n) (v : l.Valid) (init : Initial l n q) :
    m.node l.request.base = q.responder ∧ RequestAt l m.byte q := by
  have req (a : Address) (hit : l.request.Contains a) : m.byte a = n.byte a :=
    same a (.inr (.inl ((Layout.request_bounds v).1.2 a hit)))
  have all : m.Same n l.request.base 152 := same_region (Layout.request_bounds v).1.1 req
  have head : m.Same n l.request.base 32 := fun i hi => all i (by omega)
  refine ⟨head.node.trans init.responder,?_,init.request.distances.room,?_⟩
  · have count : m.byte (l.request.base+136) = n.byte (l.request.base+136) := all 136 (by decide)
    rw [count,init.request.count]
  · intro i hi
    have fit := init.request.distances.room
    have range := (half_grant (l := l) (i := 0+i) v (by omega)).1
    have bytes : m.Same n (distancePtr l (0+i)) 2 :=
      same_region range.1 (fun a hit => req a (range.2 a hit))
    have first : m.byte (distancePtr l (0+i)) = n.byte (distancePtr l (0+i)) := by
      simpa using bytes 0 (by decide)
    have second : m.byte (distancePtr l (0+i)+1) = n.byte (distancePtr l (0+i)+1) :=
      bytes 1 (by decide)
    rw [half,first,second]
    exact init.request.distances.values i hi

end Discv5.NodesRecord
