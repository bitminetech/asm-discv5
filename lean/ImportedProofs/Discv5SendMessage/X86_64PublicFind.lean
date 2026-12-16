import ImportedProofs.Discv5SendMessage.X86_64Compare

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


variable {k : Input} {c : Context l i code} {f : Context l k code} {initial other : Cpu}
    {e e' : Event}

open Discv5.SessionFind.X86_64
private theorem public_lookup (data : Lookup (byteView s.mem) l i)
    (work : s.regs.rdi = l.scratch.base)
    (id : s.regs.rsi = l.target.base)
    (ep : s.regs.rdx = l.endpoint.base) :
    (∀ n < 256, ((slotData s n).marker != 0#64) = ((i.sessions n).slot.marker != 0#64)) ∧
    (∀ n < 256, idMatches s n =
      (Reference.byteEqual (i.sessions n).slot.identifier i.idByte 32 == 1#64)) ∧
    SessionFind.reference (slotData s) (request s) (endpointBytes s) = selected i := by
  have tableAddr : table s = l.state + BitVec.ofNat 64 SessionFind.sessionsOffset := by
    unfold table context
    rw [work,byteView_read64]
    exact congrArg (· + BitVec.ofNat 64 SessionFind.sessionsOffset) data.state
  have slots : ∀ k, slotData s k = tableSlot (byteView s.mem) (l.slot k).base := by
    intro k
    unfold slotData slotAddress
    rw [tableAddr,slot_address]
    dsimp only [tableSlot]
    rw [byteView_read64,BitVec.add_zero]
    rfl
  have req : request s = fun k => (byteView s.mem).read8 (l.target.base+BitVec.ofNat 64 k) := by
    funext k
    unfold request needle
    rw [id]
    rfl
  have dest : endpointBytes s = fun k => (byteView s.mem).read8 (l.endpoint.base+BitVec.ofNat 64 k) := by
    funext k
    unfold endpointBytes endpoint
    rw [ep]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro n hn
    rw [slots,(data.slots n hn).marker]
  · intro n hn
    rw [idMatches,slots,req]
    exact field_match (data.slots n hn).id (field_identifier data.dst)
  · rw [funext slots,req,dest,table_result data]

private theorem find_comparison {s' a b : Cpu} (same : Comparable c f initial other)
    (call : FieldCall s a l .find initial.rip 25 code)
    (call' : FieldCall s' b l .find initial.rip 25 code)
    (args : FindArgs a l) (args' : FindArgs b l)
    (front : Front l i (byteView initial.mem) (byteView s.mem))
    (front' : Front l k (byteView other.mem) (byteView s'.mem)) :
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
  · exact call.sp.trans call'.sp.symm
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
          exact congrArg Event.find (X86_64.discv5_session_find.equal.publicTrace
            _ _ _ _ _ _ _ _ entry entry' eq run run').1

end Discv5.SendMessage.X86_64
