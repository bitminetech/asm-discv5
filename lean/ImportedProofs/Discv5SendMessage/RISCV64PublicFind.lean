import ImportedProofs.Discv5SendMessage.RISCV64Compare

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


variable {k : Input} {c : Context p l i code} {f : Context p l k code} {initial other : Machine}
    {e e' : Event}

open Discv5.SessionFind.RISCV64
private theorem public_lookup (data : Lookup (ramView p s) l i)
    (work : scratch s = l.scratch.base)
    (id : needle s = l.target.base)
    (ep : endpoint s = l.endpoint.base) :
    (∀ n < 256, ((slotData p s n).marker != 0#64) = ((i.sessions n).slot.marker != 0#64)) ∧
    (∀ n < 256, idMatches p s n =
      (Reference.byteEqual (i.sessions n).slot.identifier i.idByte 32 == 1#64)) ∧
    SessionFind.reference (slotData p s) (request p s) (endpointBytes p s) = selected i := by
  have tableAddr : table p s = l.state + BitVec.ofNat 64 SessionFind.sessionsOffset := by
    unfold table statePointer context
    rw [work,← view_word]
    exact congrArg (· + BitVec.ofNat 64 SessionFind.sessionsOffset) data.state
  have slots : ∀ k, slotData p s k = tableSlot (ramView p s) (l.slot k).base := by
    intro k
    unfold slotData slotAddress
    rw [tableAddr,slot_address]
    dsimp only [tableSlot]
    rw [← view_word,BitVec.add_zero]
    rfl
  have req : request p s = fun k => (ramView p s).read8 (l.target.base+BitVec.ofNat 64 k) := by
    funext k
    unfold request
    rw [id]
    rfl
  have dest : endpointBytes p s = fun k => (ramView p s).read8 (l.endpoint.base+BitVec.ofNat 64 k) := by
    funext k
    unfold endpointBytes
    rw [ep]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro n hn
    rw [slots,(data.slots n hn).marker]
  · intro n hn
    rw [idMatches,slots,req]
    exact field_match (data.slots n hn).id (field_identifier data.dst)
  · rw [funext slots,req,dest,table_result data]

private theorem find_comparison {s' a b : Machine} (same : Comparable c f initial other)
    (call : FieldCall p s a l .find c.base 32 code)
    (call' : FieldCall p s' b l .find c.base 32 code)
    (args : FindArgs a l) (args' : FindArgs b l)
    (front : Front l i (ramView p initial) (ramView p s))
    (front' : Front l k (ramView p other) (ramView p s')) :
    PublicEq p p a b := by
  have o := same.left
  have o' := same.right
  have data := (front.extend o.v (call_stack o.v o.sep call.memory).1).lookup o.v o.input
  have data' := (front'.extend o'.v (call_stack o'.v o'.sep call'.memory).1).lookup o'.v o'.input
  obtain ⟨w,id,ep,_,tab,_⟩ := find_shape o.v data args
  obtain ⟨w',id',ep',_,tab',_⟩ := find_shape o'.v data' args'
  obtain ⟨occ,tests,hit⟩ := public_lookup data w id ep
  obtain ⟨occ',tests',hit'⟩ := public_lookup data' w' id' ep'
  refine ⟨?_,?_,?_,id.trans id'.symm,ep.trans ep'.symm,
    tab.trans tab'.symm,?_,?_,hit.trans (same.choices.found.trans hit'.symm)⟩
  · unfold SessionFind.RISCV64.stackPointer
    rw [call.sp,call'.sp]
  · unfold link
    rw [call.link,call'.link]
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
          rw [← same.base] at entry' run'
          exact congrArg Event.find (RISCV64.discv5_session_find.equal.publicTrace
            _ _ _ _ _ _ _ _ _ entry entry' eq run run').1

end Discv5.SendMessage.RISCV64
