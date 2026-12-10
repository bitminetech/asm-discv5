import Models.Discv5SetEndpointX86_64Public
import Proofs.Discv5SetEndpointX86_64Result

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

/-- Public properties of the actual first linked table-update calls. -/
theorem first_child_public {s u a b x y : Cpu} {v6 : Bool}
    (same : IPPublic s u) (as : StartIP s a v6) (bs : StartIP u b v6)
    (ax : IPDone s a x v6) (by' : IPDone u b y v6) :
    Discv5.EntrySet.X86_64.SamePublic (firstLinked s a v6) (firstLinked u b v6) := by
  have sp : (firstLinked s a v6).regs.rsp = s.regs.rsp-80#64 := by
    cases v6 <;> simp [firstLinked,linked,ip4Setup,ip6Setup,movePC,Regs.set,as.sp] <;> bv_decide
  have up : (firstLinked u b v6).regs.rsp = u.regs.rsp-80#64 := by
    cases v6 <;> simp [firstLinked,linked,ip4Setup,ip6Setup,movePC,Regs.set,bs.sp] <;> bv_decide
  have sd : (firstLinked s a v6).regs.rdi = s.regs.rdi := by
    cases v6 <;> simp [firstLinked,linked,ip4Setup,ip6Setup,movePC,Regs.set,as.state]
  have ud : (firstLinked u b v6).regs.rdi = u.regs.rdi := by
    cases v6 <;> simp [firstLinked,linked,ip4Setup,ip6Setup,movePC,Regs.set,bs.state]
  have regionsS : Discv5.EntrySet.X86_64.keyLoan (firstLinked s a v6) =
      literalRegion s.rip (if v6 then expectedIP6 else expectedIP) ∧
      Discv5.EntrySet.X86_64.valueLoan (firstLinked s a v6) =
        Discv5.EntrySet.X86_64.piece (endpointRegion s) 16 (if v6 then 16 else 4) := by
    cases v6
    · exact (ip4_linked_regions s a as.state as.endpoint).2
    · exact (ip6_linked_regions s a as.state as.endpoint).2
  have regionsU : Discv5.EntrySet.X86_64.keyLoan (firstLinked u b v6) =
      literalRegion u.rip (if v6 then expectedIP6 else expectedIP) ∧
      Discv5.EntrySet.X86_64.valueLoan (firstLinked u b v6) =
        Discv5.EntrySet.X86_64.piece (endpointRegion u) 16 (if v6 then 16 else 4) := by
    cases v6
    · exact (ip4_linked_regions u b bs.state bs.endpoint).2
    · exact (ip6_linked_regions u b bs.state bs.endpoint).2
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases v6 <;> simp [firstLinked,linked,same.pc]
  · rw [sp,up,same.sp]
  · cases v6 <;> simp [firstLinked,Discv5.EntrySet.X86_64.continuation,linked_return,same.pc]
  · simp [Discv5.EntrySet.X86_64.stateAddress,sd,ud,same.statePointer]
  · rw [regionsS.1,regionsU.1,same.pc]
  · rw [regionsS.2,regionsU.2]
    simp [endpointRegion,same.endpointPointer]
  · have ainput : Discv5.EntrySet.X86_64.input (firstLinked s a v6) = addressRow s v6 := ax.input
    have binput : Discv5.EntrySet.X86_64.input (firstLinked u b v6) = addressRow u v6 := by'.input
    rw [ainput,binput]
    cases v6 <;> rfl
  · change (Discv5.EntrySet.X86_64.oldEntries (firstLinked s a v6)).map _ =
      (Discv5.EntrySet.X86_64.oldEntries (firstLinked u b v6)).map _
    have aold : Discv5.EntrySet.X86_64.oldEntries (firstLinked s a v6) = Discv5.EntrySet.X86_64.oldEntries s := ax.old
    have bold : Discv5.EntrySet.X86_64.oldEntries (firstLinked u b v6) = Discv5.EntrySet.X86_64.oldEntries u := by'.old
    rw [aold,bold]
    exact same.keys


theorem first_child_trace {g h : Grants} {s u a b x y : Cpu} {v6 : Bool}
    {left right : List Discv5.EntrySet.X86_64.Event}
    (es : Entry g s) (eu : Entry h u) (same : IPPublic s u)
    (as : StartIP s a v6) (bs : StartIP u b v6)
    (ax : IPDone s a x v6) (by' : IPDone u b y v6)
    (one : Discv5.EntrySet.X86_64.Completed (firstLinked s a v6) x left)
    (two : Discv5.EntrySet.X86_64.Completed (firstLinked u b v6) y right) : left = right := by
  have readyS : Discv5.EntrySet.X86_64.Entry g (firstLinked s a v6) := by
    cases v6
    · exact ip4_first_child_ready es as.cursor as.frame as.sp as.state as.endpoint as.direction
    · exact ip6_first_child_ready es as.cursor as.frame as.sp as.state as.endpoint as.direction
  have readyU : Discv5.EntrySet.X86_64.Entry h (firstLinked u b v6) := by
    cases v6
    · exact ip4_first_child_ready eu bs.cursor bs.frame bs.sp bs.state bs.endpoint bs.direction
    · exact ip6_first_child_ready eu bs.cursor bs.frame bs.sp bs.state bs.endpoint bs.direction
  exact _root_.X86_64.discv5_entry_set.equal.publicTrace g h _ _ _ _ _ _ readyS readyU
    (first_child_public same as bs ax by') one two

theorem update_keys_agree (a b : List Discv5.EntrySet.Entry) (x y : Discv5.EntrySet.Entry)
    (keys : a.map Discv5.EntrySet.Entry.key = b.map Discv5.EntrySet.Entry.key)
    (key : x.key = y.key)
    (decision : Discv5.EntrySet.decideUpdate a x.key = Discv5.EntrySet.decideUpdate b y.key) :
    (Discv5.EntrySet.update a x).2.map Discv5.EntrySet.Entry.key =
      (Discv5.EntrySet.update b y).2.map Discv5.EntrySet.Entry.key := by
  unfold Discv5.EntrySet.update
  rw [decision]
  cases Discv5.EntrySet.decideUpdate b y.key <;>
    simp [List.map_set, List.map_take, List.map_drop, keys, key]


theorem after_address_public {s u a b x y : Cpu} {v6 : Bool}
    (same : IPPublic s u) (as : StartIP s a v6) (bs : StartIP u b v6)
    (ax : IPDone s a x v6) (by' : IPDone u b y v6) :
    (afterAddress s v6).1 = (afterAddress u v6).1 ∧
    (afterAddress s v6).2.map Discv5.EntrySet.Entry.key =
      (afterAddress u v6).2.map Discv5.EntrySet.Entry.key := by
  have pub := first_child_public same as bs ax by'
  have decision := (Discv5.EntrySet.X86_64.same_public_outcome pub).2.2.2
  have keys := pub.2.2.2.2.2.2.2
  have key := pub.2.2.2.2.2.2.1
  have output := update_keys_agree _ _ _ _ keys key decision
  have asold : Discv5.EntrySet.X86_64.oldEntries (firstLinked s a v6) = Discv5.EntrySet.X86_64.oldEntries s := ax.old
  have buold : Discv5.EntrySet.X86_64.oldEntries (firstLinked u b v6) = Discv5.EntrySet.X86_64.oldEntries u := by'.old
  have asi : Discv5.EntrySet.X86_64.input (firstLinked s a v6) = addressRow s v6 := ax.input
  have bui : Discv5.EntrySet.X86_64.input (firstLinked u b v6) = addressRow u v6 := by'.input
  rw [asold,buold,asi,bui] at output decision
  constructor
  · unfold afterAddress Discv5.EntrySet.update
    rw [decision]
    cases Discv5.EntrySet.decideUpdate (Discv5.EntrySet.X86_64.oldEntries u) (addressRow u v6).key <;> rfl
  · exact output

end Discv5.SetEndpoint.X86_64
