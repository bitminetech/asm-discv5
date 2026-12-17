import ImportedProofs.Discv5OnNodes.Dual
import ImportedProofs.Discv5OnNodes.RISCV64Registers
import ImportedProofs.Discv5OnNodes.EndMembers
import ImportedProofs.Discv5OnNodes.Aligned
import ImportedProofs.Discv5OnNodes.RISCV64Routing

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

/-- Conditions at reachable child entries. The state arguments are computed
    by the native setup instructions, including the actual return site. -/
structure Calls (c : Driver p base l i d code initial)
    (c' : Driver p base l i d' code other) : Prop where
  image : c.image = c'.image
  dist : distances (ramView p initial) (requestPtr l i) = distances (ramView p other) (requestPtr l i)
  table : RoutingAgreement ((reader p initial).table l.scratch.base) ((reader p other).table l.scratch.base)
  rows : (activeRow (reader p initial) l i).map lookupKeys =
    (activeRow (reader p other) l i).map lookupKeys
  fixed : fixedRegs initial = fixedRegs other
  offset : ∀ j x, OnNodes.Child i.query j x →
    ∀ r : NodesRecord.Descriptor (visitLayout l i j x), r.wire.size ≤ 300 →
      (ramView p initial).read64 ((visitLayout l i j x).item.base+8#64) = (ramView p other).read64 ((visitLayout l i j x).item.base+8#64)
  retire : ∀ s s', Reached c .retire s → Reached c' .retire s' →
    RequestEnd.RISCV64.Choices (c.retire s (request_endCall s base l.scratch.base (record l (indexOf i)).base))
      (c'.retire s' (request_endCall s' base l.scratch.base (record l (indexOf i)).base))

def Released (c : Driver p base l i d code initial) (c' : Driver p base l i d' code other) :
    OnNodes.Op → Machine → Machine → Machine → Machine → Prop
  | .visit j x, s, s', t, t' =>
    ∃ (en : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i)) c.image)
      (en' : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) (nodes_recordCall s' base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i)) c'.image), ∃ ys ys',
      NodesRecord.RISCV64.Run en ys t ∧ NodesRecord.RISCV64.Run en' ys' t' ∧
      NodesRecord.RISCV64.disclosed en = NodesRecord.RISCV64.disclosed en'
  | .retire, s, s', t, t' =>
    RequestEnd.AnswerReleases l (closing l i d (reader p s) (ramView p s))
      (closing l i d' (reader p s') (ramView p s')) (borrow l code)
      (directory l (closing l i d (reader p s) (ramView p s)) d (ramView p s))
      (directory l (closing l i d' (reader p s') (ramView p s')) d' (ramView p s'))
      (ramView p (request_endCall s base l.scratch.base (record l (indexOf i)).base)) (ramView p (request_endCall s' base l.scratch.base (record l (indexOf i)).base)) (queued l d (ramView p s)) (queued l d' (ramView p s'))
      (ramView p t) (ramView p t')
  | _, _, _, _, _ => True

theorem trace (same : Comparable c c') (calls : Calls c c')
    (g : Entry c) (g' : Entry c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') :
    Aligned (Paired l i p base) es fs ∧
      Chain (Coupled (Audit c) (Audit c') (Released c c')) (route i)
        (initial,other) (es.zip fs) (t,t') := by
  have node := calls.table.initial_id g.origin.before g'.origin.before
    (record_views p initial) (record_views p other)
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
        have req := a.2.same_request b.2 (record_views p initial) (record_views p other) calls.dist
        have seeds := seed_agree g.origin.before g'.origin.before (record_views p initial)
          (record_views p other) node req calls.rows same.used
        have agree := (g.at_record a h en).bridge (g'.at_record b h' en') (seeds.accumulate i.query j)
        have firstTable := g.table_at a h
        have secondTable := g'.table_at b h'
        rw [req] at firstTable
        have tables := firstTable.trans ((calls.table.before _ _ _).trans secondTable.symm)
        have data := calls.offset j x a.1
        have ctx : DecoderContext en en' := ⟨visit_registers (p := p) (l := l) (i := i)
          (d := d) (d' := d') (code := code) (j := j) (x := x) atVisit atVisit' calls.fixed⟩
        have load := fun (r : NodesRecord.Descriptor (visitLayout l i j x)) (_ : en.item = some r) small =>
          And.intro (data r small) (ctx.complete (routing_public tables) agree)
        obtain ⟨paired,visible⟩ := pair_record calls.image env env' src dst req load (nodes_recordEvents base) run run'
        refine ⟨?_,en,en',_,_,run,run',visible⟩
        exact paired
  by_cases retire : op = .retire
  · subst op
    cases one with
    | retire h arg en run actual =>
      cases two with
      | retire h' arg' en' run' actual' =>
        subst_vars
        have keys := a.1.final_keys b.1 g.origin.before g'.origin.before
          (record_views p initial) (record_views p other)
          (fun sel => (g.rows sel).1) (fun sel => (g'.rows sel).1)
          node calls.dist calls.rows same.used
        have check := a.1.check_state b.1 (record_views p initial) (record_views p other)
          (fun sel => (g.rows sel).1) (fun sel => (g'.rows sel).1) calls.table calls.dist
        have eq := retire_trace same h h' a b
          ⟨⟨keys.row,check.peer,check.occupied⟩,keys.used,calls.retire s s' pre pre'⟩ en en' run run'
        refine ⟨?_,eq.2⟩
        rw [eq.1]
        exact .common _ (by intro _ _ _ _ bad; cases bad)
  have noVisit : ∀ j x, op ≠ .visit j x := fun j x eq => visit ⟨j,x,eq⟩
  have eq := header_trace same g g' one two noVisit retire
  refine ⟨?_,?_⟩
  swap
  · cases op <;> first | exact True.intro | contradiction | exact False.elim (noVisit _ _ rfl)
  rw [← eq]
  apply Paired.common
  cases one <;> first | exact False.elim (noVisit _ _ rfl) | intro _ _ _ _ bad; cases bad

end Discv5.OnNodes.RISCV64
