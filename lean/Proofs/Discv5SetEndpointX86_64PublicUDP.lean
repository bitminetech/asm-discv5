import Proofs.Discv5SetEndpointX86_64PublicIP

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem stored_width {initial before after stored : Cpu} {v6 : Bool}
    (portDone : StoredPort initial before after stored v6) :
    stored.regs.r14.toNat = (abiPortBytes (port initial)).length := by
  have length := congrArg (fun e : Discv5.EntrySet.Entry => e.value.length) portDone.input
  cases v6 <;> simpa [Discv5.EntrySet.X86_64.input,Discv5.EntrySet.X86_64.byteList,
    Discv5.EntrySet.X86_64.valueLoan,Discv5.EntrySet.X86_64.valueLength,
    linked,secondSetup,movePC,Regs.set,portRow] using length

theorem second_child_public {s u a b x y p q z w : Cpu} {v6 : Bool}
    (same : SamePublic s u) (as : StartIP s a v6) (bs : StartIP u b v6)
    (ax : IPDone s a x v6) (by' : IPDone u b y v6)
    (ps : StoredPort s a x p v6) (pu : StoredPort u b y q v6)
    (zs : UDPDone s p z v6) (zu : UDPDone u q w v6) :
    Discv5.EntrySet.X86_64.SamePublic (secondLinked s p) (secondLinked u q) := by
  have swidth : p.regs.r14.toNat = q.regs.r14.toNat := by
    rw [stored_width ps,stored_width pu,same.port]
  have oldS : Discv5.EntrySet.X86_64.oldEntries (secondLinked s p) = (afterAddress s v6).2 := zs.old
  have oldU : Discv5.EntrySet.X86_64.oldEntries (secondLinked u q) = (afterAddress u v6).2 := zu.old
  have inpS : Discv5.EntrySet.X86_64.input (secondLinked s p) = portRow s v6 := ps.input
  have inpU : Discv5.EntrySet.X86_64.input (secondLinked u q) = portRow u v6 := pu.input
  have address := after_address_public same.inputs as bs ax by'
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [secondLinked,linked,same.inputs.pc]
  · simp [secondLinked,linked,secondSetup,movePC,Regs.set,ps.sp,pu.sp,same.inputs.sp]
  · simp [secondLinked,Discv5.EntrySet.X86_64.continuation,linked_return,same.inputs.pc]
  · simp [Discv5.EntrySet.X86_64.stateAddress,secondLinked,linked,secondSetup,movePC,Regs.set,ps.state,pu.state,same.inputs.statePointer]
  · simp [Discv5.EntrySet.X86_64.keyLoan,Discv5.EntrySet.X86_64.keyLength,secondLinked,linked,secondSetup,movePC,Regs.set,
      ps.key,pu.key,ps.keyLen,pu.keyLen,literalRegion,same.inputs.pc]
  · simp [Discv5.EntrySet.X86_64.valueLoan,Discv5.EntrySet.X86_64.valueLength,secondLinked,linked,secondSetup,movePC,Regs.set,
      ps.sp,pu.sp,same.inputs.sp,swidth]
  · rw [inpS,inpU]
    cases v6 <;> rfl
  · rw [oldS,oldU]
    exact address.2


theorem second_ready_for_public {g : Grants} {initial before after stored : Cpu} {v6 : Bool}
    (entry : Entry g initial) (ip : IPDone initial before after v6)
    (ready : Discv5.EntrySet.X86_64.Entry g (firstLinked initial before v6))
    (firstPtr : (firstLinked initial before v6).regs.rdi = initial.regs.rdi)
    (portDone : StoredPort initial before after stored v6) :
    Discv5.EntrySet.X86_64.Entry g (secondLinked initial stored) := by
  let datum := if v6 then expectedUDP6 else expectedUDP
  have member : datum ∈ literalBindings := by cases v6 <;> decide
  have bounds : 0 < datum.2.length ∧ datum.2.length ≤ Discv5.EntrySet.keyCapacity := by cases v6 <;> decide
  have same : ∀ a, (table initial).Contains a → (secondLinked initial stored).mem.read a = after.mem.read a := by
    intro a hit
    exact (second_linked_table_same entry portDone.sp a hit).trans (portDone.table a hit)
  exact second_ready_after_first entry portDone.cursor portDone.frame portDone.sp portDone.state portDone.direction
    member portDone.key portDone.keyLen bounds portDone.width ready ip.result firstPtr same

theorem second_child_trace {g h : Grants} {s u a b x y p q z w : Cpu} {v6 : Bool}
    {left right : List Discv5.EntrySet.X86_64.Event}
    (es : Entry g s) (eu : Entry h u) (same : SamePublic s u)
    (as : StartIP s a v6) (bs : StartIP u b v6) (ax : IPDone s a x v6) (by' : IPDone u b y v6)
    (ps : StoredPort s a x p v6) (pu : StoredPort u b y q v6)
    (zs : UDPDone s p z v6) (zu : UDPDone u q w v6)
    (rs : Discv5.EntrySet.X86_64.Entry g (firstLinked s a v6))
    (ru : Discv5.EntrySet.X86_64.Entry h (firstLinked u b v6))
    (ptrS : (firstLinked s a v6).regs.rdi = s.regs.rdi)
    (ptrU : (firstLinked u b v6).regs.rdi = u.regs.rdi)
    (one : Discv5.EntrySet.X86_64.Completed (secondLinked s p) z left)
    (two : Discv5.EntrySet.X86_64.Completed (secondLinked u q) w right) : left = right :=
  _root_.X86_64.discv5_entry_set.equal.publicTrace g h _ _ _ _ _ _
    (second_ready_for_public es ax rs ptrS ps) (second_ready_for_public eu by' ru ptrU pu)
    (second_child_public same as bs ax by' ps pu zs zu) one two

theorem after_endpoint_outcome {s u a b x y p q z w : Cpu} {v6 : Bool}
    (same : SamePublic s u) (as : StartIP s a v6) (bs : StartIP u b v6)
    (ax : IPDone s a x v6) (by' : IPDone u b y v6)
    (ps : StoredPort s a x p v6) (pu : StoredPort u b y q v6)
    (zs : UDPDone s p z v6) (zu : UDPDone u q w v6) :
    (afterEndpoint s v6).1 = (afterEndpoint u v6).1 := by
  have pub :=  second_child_public same as bs ax by' ps pu zs zu
  have decision := (Discv5.EntrySet.X86_64.same_public_outcome pub).2.2.2
  have oldS : Discv5.EntrySet.X86_64.oldEntries (secondLinked s p) = (afterAddress s v6).2 := zs.old
  have oldU : Discv5.EntrySet.X86_64.oldEntries (secondLinked u q) = (afterAddress u v6).2 := zu.old
  have inpS : Discv5.EntrySet.X86_64.input (secondLinked s p) = portRow s v6 := ps.input
  have inpU : Discv5.EntrySet.X86_64.input (secondLinked u q) = portRow u v6 := pu.input
  rw [oldS,oldU,inpS,inpU] at decision
  unfold afterEndpoint Discv5.EntrySet.update
  rw [decision]
  cases Discv5.EntrySet.decideUpdate (afterAddress u v6).2 (portRow u v6).key <;> rfl

end Discv5.SetEndpoint.X86_64
