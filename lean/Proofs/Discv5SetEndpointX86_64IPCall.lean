import Proofs.Discv5SetEndpointX86_64Inputs

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

structure IPDone (initial before after : Cpu) (v6 : Bool) : Prop where
  frame : PostFrame initial after.mem
  sp : after.regs.rsp = before.regs.rsp
  state : after.regs.rbx = before.regs.rbx
  endpoint : after.regs.rbp = before.regs.rbp
  accumulator : after.regs.r15 = before.regs.r15
  direction : after.flags.df = before.flags.df
  saved : ∀ j < 6, after.mem.readN (saveAddress initial j) 8 = before.mem.readN (saveAddress initial j) 8
  returnWord : after.mem.readSize .q initial.regs.rsp = before.mem.readSize .q initial.regs.rsp
  result : Discv5.EntrySet.X86_64.Result
    (if v6 then linked (ip6Setup initial before) initial.rip 30 (entrySetTarget initial.rip)
     else linked (ip4Setup initial before) initial.rip 18 (entrySetTarget initial.rip)) after
  old : Discv5.EntrySet.X86_64.oldEntries
    (if v6 then linked (ip6Setup initial before) initial.rip 30 (entrySetTarget initial.rip)
     else linked (ip4Setup initial before) initial.rip 18 (entrySetTarget initial.rip)) =
    Discv5.EntrySet.X86_64.oldEntries initial
  input : Discv5.EntrySet.X86_64.input
    (if v6 then linked (ip6Setup initial before) initial.rip 30 (entrySetTarget initial.rip)
     else linked (ip4Setup initial before) initial.rip 18 (entrySetTarget initial.rip)) = addressRow initial v6
  native : ∃ events, Discv5.EntrySet.X86_64.Completed
    (if v6 then linked (ip6Setup initial before) initial.rip 30 (entrySetTarget initial.rip)
     else linked (ip4Setup initial before) initial.rip 18 (entrySetTarget initial.rip)) after events

def afterAddress (s : Cpu) (v6 : Bool) : Discv5.EntrySet.Outcome × List Discv5.EntrySet.Entry :=
  Discv5.EntrySet.update (Discv5.EntrySet.X86_64.oldEntries s) (addressRow s v6)

theorem IPDone.status {initial before after : Cpu} {v6 : Bool} (done : IPDone initial before after v6) :
    after.regs.rax = Discv5.EntrySet.X86_64.returnCode (afterAddress initial v6).1 := by
  have status := done.result.1
  rw [done.old,done.input] at status
  exact status

theorem ip4_call_frame {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 13 s) (frame : StackFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (state : s.regs.rbx = initial.regs.rdi) (endpoint : s.regs.rbp = initial.regs.rsi)
    (direction : s.flags.df = false) :
    ∃ t events, Replay g initial.rip (continuation initial) s events t ∧
      events.length ≤ 6506 ∧ Cursor initial.rip 19 t ∧ IPDone initial s t false := by
  let v := ip4Setup initial s
  let u := linked v initial.rip 18 (entrySetTarget initial.rip)
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (ip4_registers initial s).2.2.2.2.2.trans sp
  have vf : StackFrame initial v.mem := by simpa [v,ip4Setup,movePC] using frame
  have uf : StackFrame initial u.mem := StackFrame.linked entry vf vsp 18 (entrySetTarget initial.rip)
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by simp only [u,linked,Regs.set,vsp]; bv_decide
  have ptr : u.regs.rdi = initial.regs.rdi := by simp [u,linked,v,ip4Setup,movePC,Regs.set,state]
  have vptr : v.regs.rdi = initial.regs.rdi := by simp [v,ip4Setup,movePC,Regs.set,state]
  have tableEq : Discv5.EntrySet.X86_64.table u = table initial := by
    simp [Discv5.EntrySet.X86_64.table,Discv5.EntrySet.X86_64.countAddress,
      Discv5.EntrySet.X86_64.stateAddress,Discv5.SetEndpoint.X86_64.table,ptr]
  obtain ⟨t,child,path,result,ret,live,restored,bound,bx,bp,_,_,_,r15,df,native⟩ :=
    ip4_first_call entry cursor frame sp state endpoint direction
  have outside := first_child_frame uf usp tableEq result
  have preserved := entry_call_preserves_stack entry vsp vptr result
  have frame' : PostFrame initial t.mem := outside
  have here : t.rip = sitePC initial.rip 19 := by
    rw [ret,site_add _ 18 19 (5#64) (by decide)]
  have endCursor : Cursor initial.rip 19 t := ⟨caller_image_after_first entry frame',live,here⟩
  refine ⟨t,_,path,?_,endCursor,⟨frame',restored,bx,bp,r15,df,?_,?_,result,?_,?_,⟨child,native⟩⟩⟩
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]; omega
  · simpa [v,ip4Setup,movePC] using preserved.1
  · simpa [v,ip4Setup,movePC] using preserved.2
  · exact uf.oldEntries entry ptr
  · exact ip4_input_row entry frame sp endpoint

theorem ip6_call_frame {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 25 s) (frame : StackFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (state : s.regs.rbx = initial.regs.rdi) (endpoint : s.regs.rbp = initial.regs.rsi)
    (direction : s.flags.df = false) :
    ∃ t events, Replay g initial.rip (continuation initial) s events t ∧
      events.length ≤ 6506 ∧ Cursor initial.rip 31 t ∧ IPDone initial s t true := by
  let v := ip6Setup initial s
  let u := linked v initial.rip 30 (entrySetTarget initial.rip)
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (ip6_registers initial s).2.2.2.2.2.trans sp
  have vf : StackFrame initial v.mem := by simpa [v,ip6Setup,movePC] using frame
  have uf : StackFrame initial u.mem := StackFrame.linked entry vf vsp 30 (entrySetTarget initial.rip)
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by simp only [u,linked,Regs.set,vsp]; bv_decide
  have ptr : u.regs.rdi = initial.regs.rdi := by simp [u,linked,v,ip6Setup,movePC,Regs.set,state]
  have vptr : v.regs.rdi = initial.regs.rdi := by simp [v,ip6Setup,movePC,Regs.set,state]
  have tableEq : Discv5.EntrySet.X86_64.table u = table initial := by
    simp [Discv5.EntrySet.X86_64.table,Discv5.EntrySet.X86_64.countAddress,
      Discv5.EntrySet.X86_64.stateAddress,Discv5.SetEndpoint.X86_64.table,ptr]
  obtain ⟨t,child,path,result,ret,live,restored,bound,bx,bp,_,_,_,r15,df,native⟩ :=
    ip6_first_call entry cursor frame sp state endpoint direction
  have outside := first_child_frame uf usp tableEq result
  have preserved := entry_call_preserves_stack entry vsp vptr result
  have frame' : PostFrame initial t.mem := outside
  have here : t.rip = sitePC initial.rip 31 := by
    rw [ret,site_add _ 30 31 (5#64) (by decide)]
  have endCursor : Cursor initial.rip 31 t := ⟨caller_image_after_first entry frame',live,here⟩
  refine ⟨t,_,path,?_,endCursor,⟨frame',restored,bx,bp,r15,df,?_,?_,result,?_,?_,⟨child,native⟩⟩⟩
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]; omega
  · simpa [v,ip6Setup,movePC] using preserved.1
  · simpa [v,ip6Setup,movePC] using preserved.2
  · exact uf.oldEntries entry ptr
  · exact ip6_input_row entry frame sp endpoint

end Discv5.SetEndpoint.X86_64
