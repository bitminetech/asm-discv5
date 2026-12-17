import ImportedProofs.Discv5OnNodes.Dual
import ImportedProofs.Discv5OnNodes.EndMembers
import ImportedProofs.Discv5OnNodes.Aligned
import ImportedProofs.Discv5OnNodes.X86_64Routing

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

/-- Conditions at reachable child entries. The state arguments are computed
    by the native setup instructions, including the actual return site. -/
structure Calls (c : Driver l i d code initial)
    (c' : Driver l i d' code other) : Prop where
  image : c.image = c'.image
  dist : distances (byteView initial.mem) (requestPtr l i) = distances (byteView other.mem) (requestPtr l i)
  table : RoutingAgreement ((reader initial).table l.scratch.base) ((reader other).table l.scratch.base)
  rows : (activeRow (reader initial) l i).map lookupKeys =
    (activeRow (reader other) l i).map lookupKeys
  offset : ∀ j x, OnNodes.Child i.query j x →
    ∀ r : NodesRecord.Descriptor (visitLayout l i j x), r.wire.size ≤ 300 →
      (byteView initial.mem).read64 ((visitLayout l i j x).item.base+8#64) = (byteView other.mem).read64 ((visitLayout l i j x).item.base+8#64)
  grants : ∀ j x s s', Reached c (.visit j x) s → Reached c' (.visit j x) s' →
    ∀ (e : NodesRecord.X86_64.Entry (visitLayout l i j x) (nodes_recordCall initial.rip s) c.image)
      (f : NodesRecord.X86_64.Entry (visitLayout l i j x) (nodes_recordCall other.rip s') c'.image),
      NodesRecord.X86_64.Interface e → NodesRecord.X86_64.Interface f →
      DecoderGrants e f
  retire : ∀ s s', Reached c .retire s → Reached c' .retire s' →
    RequestEnd.X86_64.Choices (c.retire s (request_endCall initial.rip s))
      (c'.retire s' (request_endCall other.rip s'))

def Released (c : Driver l i d code initial) (c' : Driver l i d' code other) :
    OnNodes.Op → Cpu → Cpu → Cpu → Cpu → Prop
  | .visit j x, s, s', t, t' =>
    ∃ (en : NodesRecord.X86_64.Entry (visitLayout l i j x) (nodes_recordCall initial.rip s) c.image)
      (en' : NodesRecord.X86_64.Entry (visitLayout l i j x) (nodes_recordCall other.rip s') c'.image), ∃ ys ys',
      NodesRecord.X86_64.Run en ys t ∧ NodesRecord.X86_64.Run en' ys' t' ∧
      NodesRecord.X86_64.disclosed en = NodesRecord.X86_64.disclosed en'
  | .retire, s, s', t, t' =>
    RequestEnd.AnswerReleases l (closing l i d (reader s) (byteView s.mem))
      (closing l i d' (reader s') (byteView s'.mem)) (borrow l code)
      (directory l (closing l i d (reader s) (byteView s.mem)) d (byteView s.mem))
      (directory l (closing l i d' (reader s') (byteView s'.mem)) d' (byteView s'.mem))
      (byteView (request_endCall initial.rip s).mem) (byteView (request_endCall other.rip s').mem) (queued l d (byteView s.mem)) (queued l d' (byteView s'.mem))
      (byteView t.mem) (byteView t'.mem)
  | _, _, _, _, _ => True

theorem trace (same : Comparable c c') (calls : Calls c c')
    (g : Entry auth c) (g' : Entry auth c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') :
    Aligned (Paired l i) es fs ∧
      Chain (Coupled (Audit auth c) (Audit auth c') (Released c c')) (route i)
        (initial,other) (es.zip fs) (t,t') := by
  have node := calls.table.initial_id g.origin.before g'.origin.before
    (record_views initial) (record_views other)
  apply couple (g.refined left) (g'.refined right)
  intro op s e t s' f t' first second
  obtain ⟨one,⟨pre,atVisit⟩,a⟩ := first
  obtain ⟨two,⟨pre',atVisit'⟩,b⟩ := second
  refine And.imp_right (fun allowed => ⟨one,two,allowed⟩) ?_
  by_cases visit : ∃ j x, op = .visit j x
  · obtain ⟨j,x,rfl⟩ := visit
    cases one with
    | visit h arg en env run actual =>
      cases two with
      | visit h' arg' en' env' run' actual' =>
        subst_vars
        have src := g.visit_source a h en
        have dst := g'.visit_source b h' en'
        have req := a.2.same_request b.2 (record_views initial) (record_views other) calls.dist
        have seeds := seed_agree g.origin.before g'.origin.before (record_views initial)
          (record_views other) node req calls.rows same.used
        have agree := (g.at_record a h en).bridge (g'.at_record b h' en') (seeds.accumulate i.query j)
        have firstTable := g.table_at a h
        have secondTable := g'.table_at b h'
        rw [req] at firstTable
        have tables := firstTable.trans ((calls.table.before _ _ _).trans secondTable.symm)
        have data := calls.offset j x a.1
        have grants := calls.grants j x s s' pre pre' en en' env env'
        have regs := (visit_registers (j := j) (x := x) (l := l) (i := i) (d := d) (code := code) (initial := initial) (s := s) atVisit).trans
          (visit_registers (j := j) (x := x) (l := l) (i := i) (d := d') (code := code) (initial := other) (s := s') atVisit').symm
        have load := fun (r : NodesRecord.Descriptor (visitLayout l i j x)) (_ : en.item = some r) small =>
          And.intro (data r small) (grants.complete regs (routing_public tables) agree)
        obtain ⟨paired,visible⟩ := pair_record calls.image (h.pc.trans ((congrArg (fun p => childPC p .nodes_record) same.start).trans h'.pc.symm)) env env' src dst req load (nodes_recordEvents other.rip (top l)) run run'
        refine ⟨?_,en,en',_,_,run,run',visible⟩
        rw [show nodes_recordEvents initial.rip (top l) = nodes_recordEvents other.rip (top l) by rw [same.start]]
        exact paired
  by_cases retire : op = .retire
  · subst op
    cases one with
    | retire h arg en run actual =>
      cases two with
      | retire h' arg' en' run' actual' =>
        subst_vars
        have keys := a.1.final_keys b.1 g.origin.before g'.origin.before
          (record_views initial) (record_views other)
          (fun sel => (g.rows sel).1) (fun sel => (g'.rows sel).1)
          node calls.dist calls.rows same.used
        have check := a.1.check_state b.1 (record_views initial) (record_views other)
          (fun sel => (g.rows sel).1) (fun sel => (g'.rows sel).1) calls.table calls.dist
        have eq := retire_trace same h h' a b
          ⟨⟨keys.row,check.peer,check.occupied⟩,keys.used,calls.retire s s' pre pre'⟩ en en' run run'
        refine ⟨?_,eq.2⟩
        rw [eq.1,same.start]
        exact .common _ (by intro _ _ _ _ bad; cases bad)
  have noVisit : ∀ j x, op ≠ .visit j x := fun j x eq => visit ⟨j,x,eq⟩
  have eq := header_trace same g g' one two noVisit retire
  refine ⟨?_,?_⟩
  swap
  · cases op <;> first | exact True.intro | contradiction | exact False.elim (noVisit _ _ rfl)
  rw [← eq]
  apply Paired.common
  cases one <;> first | exact False.elim (noVisit _ _ rfl) | intro _ _ _ _ bad; cases bad

end Discv5.OnNodes.X86_64
