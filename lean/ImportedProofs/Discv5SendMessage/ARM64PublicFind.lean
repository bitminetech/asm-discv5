import ImportedProofs.Discv5SendMessage.ARM64Compare

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


variable {k : Input} {c : Context l i code} {f : Context l k code} {initial other : State}
    {e e' : Event}

open Discv5.SessionFind.ARM64
private theorem public_lookup (data : Lookup s.mem l i)
    (work : s.readReg64 .x0 = l.scratch.base)
    (id : s.readReg64 .x1 = l.target.base)
    (ep : s.readReg64 .x2 = l.endpoint.base) :
    (∀ n < 256, ((slotData s n).marker != 0#64) = ((i.sessions n).slot.marker != 0#64)) ∧
    (∀ n < 256, idMatches s n =
      (Reference.byteEqual (i.sessions n).slot.identifier i.idByte 32 == 1#64)) ∧
    SessionFind.reference (slotData s) (request s) (endpointBytes s) = selected i := by
  have tableAddr : table s = l.state + BitVec.ofNat 64 SessionFind.sessionsOffset := by
    unfold table context
    rw [work]
    exact congrArg (· + BitVec.ofNat 64 SessionFind.sessionsOffset) data.state
  have slots : ∀ k, slotData s k = tableSlot s.mem (l.slot k).base := by
    intro k
    unfold slotData slotAddress readSlot
    rw [tableAddr,slot_address]
    dsimp only [tableSlot,SessionFind.identifierOffset]
    simp only [BitVec.add_zero]
    rfl
  have req : request s = fun k => s.mem.read8 (l.target.base+BitVec.ofNat 64 k) := by
    funext k
    unfold request needle
    rw [id]

  have dest : endpointBytes s = fun k => s.mem.read8 (l.endpoint.base+BitVec.ofNat 64 k) := by
    funext k
    unfold endpointBytes endpoint
    rw [ep]

  refine ⟨?_,?_,?_⟩
  · intro n hn
    rw [slots,(data.slots n hn).marker]
  · intro n hn
    rw [idMatches,slots,req]
    exact field_match (data.slots n hn).id (field_identifier data.dst)
  · rw [funext slots,req,dest,table_result data]

private theorem find_comparison {s' a b : State} (same : Comparable c f initial other)
    (call : FieldCall s a l .find initial.pc 27 code)
    (call' : FieldCall s' b l .find initial.pc 27 code)
    (args : FindArgs a l) (args' : FindArgs b l)
    (front : Front l i initial.mem s.mem)
    (front' : Front l k other.mem s'.mem) :
    PublicEq a b := by
  have o := same.left
  have o' := same.right
  have data := (front.extend o.v (call_stack o.v o.sep call.memory).1).lookup o.v o.input
  have data' := (front'.extend o'.v (call_stack o'.v o'.sep call'.memory).1).lookup o'.v o'.input
  obtain ⟨w,id,ep,_,tab,_⟩ := find_shape o.v data args
  obtain ⟨w',id',ep',_,tab',_⟩ := find_shape o'.v data' args'
  obtain ⟨occ,tests,hit⟩ := public_lookup data w id ep
  obtain ⟨occ',tests',hit'⟩ := public_lookup data' w' id' ep'
  refine ⟨call.pc.trans call'.pc.symm,?_,?_,?_,id.trans id'.symm,ep.trans ep'.symm,
    tab.trans tab'.symm,?_,?_,hit.trans (same.choices.found.trans hit'.symm)⟩
  · unfold SessionFind.ARM64.stack
    rw [call.sp,call'.sp]
  · exact call.link.trans call'.link.symm
  · unfold context
    rw [w,w']
  · intro n hn
    exact (occ n hn).trans ((same.choices.occupied n hn).trans (occ' n hn).symm)
  · intro n hn
    exact (tests n hn).trans ((same.choices.tests n hn).trans (tests' n hn).symm)

theorem find_trace (same : Comparable c f initial other)
    (left : Observed c initial .find e) (right : Observed f other .find e') : e = e' := by
  cases left with
  | find call args front step =>
    cases right with
    | find call' args' front' step' =>
      rw [← same.start] at call'
      have eq := find_comparison same call call' args args' front front'
      cases step with
      | find entry run =>
        cases step' with
        | find entry' run' =>
          exact congrArg Event.find (ARM64.discv5_session_find.equal.publicTrace
            _ _ _ _ _ _ entry entry' eq run run').1

end Discv5.SendMessage.ARM64
