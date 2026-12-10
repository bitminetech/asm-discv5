import Proofs.Discv5SetEndpointX86_64Positive

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

def firstLinked (initial before : Cpu) (v6 : Bool) : Cpu :=
  if v6 then linked (ip6Setup initial before) initial.rip 30 (entrySetTarget initial.rip)
  else linked (ip4Setup initial before) initial.rip 18 (entrySetTarget initial.rip)

def secondLinked (initial stored : Cpu) : Cpu :=
  linked (secondSetup initial stored) initial.rip 49 (entrySetTarget initial.rip)

def afterEndpoint (initial : Cpu) (v6 : Bool) : Discv5.EntrySet.Outcome × List Discv5.EntrySet.Entry :=
  Discv5.EntrySet.update (afterAddress initial v6).2 (portRow initial v6)

theorem second_old_rows {g : Grants} {initial before after stored : Cpu} {v6 : Bool}
    (entry : Entry g initial) (ip : IPDone initial before after v6)
    (ready : Discv5.EntrySet.X86_64.Entry g (firstLinked initial before v6))
    (firstPtr : (firstLinked initial before v6).regs.rdi = initial.regs.rdi)
    (port : StoredPort initial before after stored v6) :
    Discv5.EntrySet.X86_64.oldEntries (secondLinked initial stored) = (afterAddress initial v6).2 := by
  let first := firstLinked initial before v6
  let next := secondLinked initial stored
  have firstPtr' : first.regs.rdi = initial.regs.rdi := firstPtr
  have nextPtr : next.regs.rdi = initial.regs.rdi := by
    simp [next,secondLinked,linked,secondSetup,movePC,Regs.set,port.state]
  have same : ∀ a, (table initial).Contains a → next.mem.read a = after.mem.read a := by
    intro a hit
    exact (second_linked_table_same entry port.sp a hit).trans (port.table a hit)
  have result : Discv5.EntrySet.X86_64.Result first after := ip.result
  have view := entry_update_view ready result
  let rows := (Discv5.EntrySet.update (Discv5.EntrySet.X86_64.oldEntries first)
    (Discv5.EntrySet.X86_64.input first)).2
  have countWord : after.mem.readSize .q (Discv5.EntrySet.X86_64.countAddress initial) =
      BitVec.ofNat 64 rows.length := by
    simpa [Discv5.EntrySet.X86_64.countAddress,Discv5.EntrySet.X86_64.stateAddress,firstPtr] using view.1
  have contents : Discv5.EntrySet.X86_64.entries initial after.mem rows.length = rows := by
    have pointers : Discv5.EntrySet.X86_64.entries first after.mem rows.length =
        Discv5.EntrySet.X86_64.entries initial after.mem rows.length := by
      simp [Discv5.EntrySet.X86_64.entries,Discv5.EntrySet.X86_64.readSlot,
        Discv5.EntrySet.X86_64.slotByte,Discv5.EntrySet.X86_64.slotAddress,
        Discv5.EntrySet.X86_64.entriesAddress,Discv5.EntrySet.X86_64.stateAddress,firstPtr']
    exact pointers.symm.trans view.2.1
  have retained := retained_table_view entry nextPtr same countWord contents view.2.2.1 view.2.2.2.2
  have rowEq : rows = (afterAddress initial v6).2 := by
    simp only [rows,first,firstLinked,ip.old,ip.input,afterAddress]
  exact retained.2.trans rowEq

structure UDPDone (initial stored after : Cpu) (v6 : Bool) : Prop where
  cursor : Cursor initial.rip 50 after
  frame : PostFrame initial after.mem
  sp : after.regs.rsp = initial.regs.rsp-72#64
  previous : after.regs.r15 = Discv5.EntrySet.X86_64.returnCode (afterAddress initial v6).1
  status : after.regs.rax = Discv5.EntrySet.X86_64.returnCode (afterEndpoint initial v6).1
  saved : ∀ j < 6, after.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!
  returnWord : after.mem.readSize .q initial.regs.rsp = continuation initial
  result : Discv5.EntrySet.X86_64.Result (secondLinked initial stored) after
  old : Discv5.EntrySet.X86_64.oldEntries (secondLinked initial stored) = (afterAddress initial v6).2
  native : ∃ events, Discv5.EntrySet.X86_64.Completed (secondLinked initial stored) after events

theorem udp_call {g : Grants} {initial before after stored : Cpu} {v6 : Bool}
    (entry : Entry g initial) (ip : IPDone initial before after v6)
    (ready : Discv5.EntrySet.X86_64.Entry g (firstLinked initial before v6))
    (firstPtr : (firstLinked initial before v6).regs.rdi = initial.regs.rdi)
    (port : StoredPort initial before after stored v6) :
    ∃ t events, Replay g initial.rip (continuation initial) stored events t ∧
      events.length ≤ 6506 ∧ UDPDone initial stored t v6 := by
  let datum := if v6 then expectedUDP6 else expectedUDP
  let first := firstLinked initial before v6
  let v := secondSetup initial stored
  let u := secondLinked initial stored
  have member : datum ∈ literalBindings := by cases v6 <;> decide
  have bounds : 0 < datum.2.length ∧ datum.2.length ≤ Discv5.EntrySet.keyCapacity := by cases v6 <;> decide
  have key : stored.regs.r12 = (literalRegion initial.rip datum).base := port.key
  have keyLen : stored.regs.r13.toNat = datum.2.length := port.keyLen
  have firstResult : Discv5.EntrySet.X86_64.Result first after := ip.result
  have same : ∀ a, (table initial).Contains a → u.mem.read a = after.mem.read a := by
    intro a hit
    exact (second_linked_table_same entry port.sp a hit).trans (port.table a hit)
  obtain ⟨t,child,path,result,ret,live,restored,bound,_,_,_,_,_,r15,_,native⟩ :=
    second_call_after_first entry port.cursor port.frame port.sp port.state port.direction member key keyLen
      bounds port.width ready firstResult firstPtr same
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (second_setup_registers initial stored).2.2.2.2.2.trans port.sp
  have vptr : v.regs.rdi = initial.regs.rdi := by simp [v,secondSetup,movePC,Regs.set,port.state]
  have uf : PostFrame initial u.mem := port.frame.secondLinked entry port.sp
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by
    change v.regs.rsp - 8#64 = _
    rw [vsp]
    bv_decide
  have tableEq : Discv5.EntrySet.X86_64.table u = table initial := by
    simp [u,secondLinked,linked,secondSetup,movePC,Regs.set,Discv5.EntrySet.X86_64.table,
      Discv5.EntrySet.X86_64.countAddress,Discv5.EntrySet.X86_64.stateAddress,
      Discv5.SetEndpoint.X86_64.table,port.state]
  have frame : PostFrame initial t.mem := by
    intro a noStack noTable
    have res : Discv5.EntrySet.X86_64.Result u t := result
    have unchanged := res.2.2.2.2 a (fun hit => noStack (child_stack_subset usp a hit)) (by rwa [tableEq])
    exact unchanged.trans (uf a noStack noTable)
  have preserved := entry_call_preserves_stack entry vsp vptr result
  have here : t.rip = sitePC initial.rip 50 := by rw [ret,site_add _ 49 50 (5#64) (by decide)]
  have atNext : Cursor initial.rip 50 t := ⟨caller_image_after_first entry frame,live,here⟩
  have old := second_old_rows entry ip ready firstPtr port
  have status : t.regs.rax = Discv5.EntrySet.X86_64.returnCode (afterEndpoint initial v6).1 := by
    have res : Discv5.EntrySet.X86_64.Result (secondLinked initial stored) t := result
    have h : t.regs.rax = Discv5.EntrySet.X86_64.returnCode
        (Discv5.EntrySet.update (Discv5.EntrySet.X86_64.oldEntries (secondLinked initial stored))
          (Discv5.EntrySet.X86_64.input (secondLinked initial stored))).1 := res.1
    have input : Discv5.EntrySet.X86_64.input (secondLinked initial stored) = portRow initial v6 := port.input
    rw [old,input] at h
    exact h
  refine ⟨t,_,path,?_,⟨atNext,frame,restored.trans port.sp,r15.trans port.status,status,?_,?_,result,old,⟨child,native⟩⟩⟩
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]; omega
  · intro j fit
    exact (preserved.1 j fit).trans (port.saved j fit)
  · exact preserved.2.trans port.returnWord

theorem udp_finish {g : Grants} {initial stored after : Cpu} {v6 : Bool}
    (entry : Entry g initial) (done : UDPDone initial stored after v6) :
    ∃ t events, Replay g initial.rip (continuation initial) after events t ∧ events.length ≤ 20 ∧
      t.rip = continuation initial ∧ t.ms = none ∧ t.regs.rsp = initial.regs.rsp+8#64 ∧
      keptABI initial t ∧ t.mem = after.mem ∧
      t.regs.rax = (Discv5.EntrySet.X86_64.returnCode (afterAddress initial v6).1 |||
        Discv5.EntrySet.X86_64.returnCode (afterEndpoint initial v6).1) := by
  let u := recordResult after (sitePC initial.rip 51)
  obtain ⟨record,atFinish⟩ := record_result_at (j:=51) entry done.cursor rfl (by decide)
  have sp : u.regs.rsp = initial.regs.rsp-72#64 := by simp [u,recordResult,Regs.set,done.sp]
  have words : ∀ j < 6, u.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]! := done.saved
  have ret : u.mem.readSize .q initial.regs.rsp = continuation initial := done.returnWord
  have status : u.regs.r15 = (Discv5.EntrySet.X86_64.returnCode (afterAddress initial v6).1 |||
      Discv5.EntrySet.X86_64.returnCode (afterEndpoint initial v6).1) := by
    simp [u,recordResult,Regs.set,done.previous,done.status]
  obtain ⟨t,tail,pc,live,rsp,abi,mem,rax⟩ := finish_from_result entry atFinish sp words ret
  have path := record.append tail
  refine ⟨t,_,path,?_,pc,live,rsp,abi,?_,rax.trans status⟩
  · simp [finishTrace,restoreTrace]
  · simpa [u,recordResult] using mem

end Discv5.SetEndpoint.X86_64
