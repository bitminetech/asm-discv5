import Proofs.Discv5SetEndpointX86_64PeerReplay

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem dispatch_granted {g : Grants} {initial : Cpu} (entry : Entry g initial) :
    AllGranted g initial [.caller ⟨sitePC initial.rip 10,4,
      some ((endpointRegion initial).base+8#64,8),none⟩, marked initial.rip 11] := by
  intro event member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · simpa using endpoint_word_granted entry (i := 10) (off := 8) (Or.inl rfl) (Or.inr rfl)
  · exact marked_granted entry 11

theorem start_ip4_granted {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (family4 : family initial = 4#64) :
    ∃ s events, Replay g initial.rip (continuation initial) initial events s ∧
      AllGranted g initial events ∧ StartIP initial s false := by
  obtain ⟨u,pro,cu,bx,bp,sp,acc,frame,words,df⟩ := prologue entry
  have endpoint : u.regs.rbp = (endpointRegion initial).base := by simpa [endpointRegion] using bp
  obtain ⟨dispatch,atBranch⟩ := family_dispatch entry cu endpoint frame
  have branch := family_branch_four entry atBranch family4
  let s := (familyCompared initial u).setRip (sitePC initial.rip 13)
  have sc : Cursor initial.rip 13 s := ⟨atBranch.loaded,atBranch.live,rfl⟩
  have sf : StackFrame initial s.mem := by simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip] using frame
  have path := pro.append (dispatch.append branch)
  refine ⟨s,_,path,?_,⟨sc,sf,?_,?_,?_,?_,?_,?_,sf.returnWord entry⟩⟩
  · apply AllGranted.append (prologue_granted entry)
    apply AllGranted.append (dispatch_granted entry)
    simpa using marked_list_granted entry [12]
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using sp
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using bx
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using bp
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set,Flags.sub,Flags.fromResult,df] using entry.directionClear
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using acc
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip] using words

theorem start_ip6_granted {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (family6 : family initial = 6#64) :
    ∃ s events, Replay g initial.rip (continuation initial) initial events s ∧ AllGranted g initial events ∧ StartIP initial s true := by
  obtain ⟨u,pro,cu,bx,bp,sp,acc,frame,words,df⟩ := prologue entry
  have endpoint : u.regs.rbp = (endpointRegion initial).base := by simpa [endpointRegion] using bp
  obtain ⟨dispatch,atBranch⟩ := family_dispatch entry cu endpoint frame
  have other : family initial ≠ 4#64 := by rw [family6]; decide
  have branch := family_branch_other entry atBranch other
  let v := (familyCompared initial u).setRip (sitePC initial.rip 23)
  have vc : Cursor initial.rip 23 v := ⟨atBranch.loaded,atBranch.live,rfl⟩
  have value : v.regs.rax = family initial := by simp [v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set]
  obtain ⟨compare,atSix⟩ := family6_compare entry vc value
  have six := family_branch_six entry atSix family6
  let s := (family6Compared initial v).setRip (sitePC initial.rip 25)
  have sc : Cursor initial.rip 25 s := ⟨atSix.loaded,atSix.live,rfl⟩
  have sf : StackFrame initial s.mem := by
    simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip] using frame
  have path := pro.append (dispatch.append (branch.append (compare.append six)))
  refine ⟨s,_,path,?_,⟨sc,sf,?_,?_,?_,?_,?_,?_,sf.returnWord entry⟩⟩
  · apply AllGranted.append (prologue_granted entry)
    apply AllGranted.append (dispatch_granted entry)
    simpa using marked_list_granted entry [12,23,24]
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using sp
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using bx
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using bp
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set,Flags.sub,Flags.fromResult,df] using entry.directionClear
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using acc
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip] using words


theorem ip4_call_frame_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 13 s) (frame : StackFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (state : s.regs.rbx = initial.regs.rdi) (endpoint : s.regs.rbp = initial.regs.rsi)
    (direction : s.flags.df = false) :
    ∃ t events, Replay g initial.rip (continuation initial) s events t ∧
      AllGranted g initial events ∧ events.length ≤ 6506 ∧ Cursor initial.rip 19 t ∧ IPDone initial s t false := by
  let v := ip4Setup initial s
  let u := linked v initial.rip 18 (entrySetTarget initial.rip)
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (ip4_registers initial s).2.2.2.2.2.trans sp
  have vf : StackFrame initial v.mem := by simpa [v,ip4Setup,movePC] using frame
  have uf : StackFrame initial u.mem := StackFrame.linked entry vf vsp 18 (entrySetTarget initial.rip)
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by simp only [u,linked,Regs.set,vsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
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
  refine ⟨t,_,path,?_,?_,endCursor,⟨frame',restored,bx,bp,r15,df,?_,?_,result,?_,?_,⟨child,native⟩⟩⟩
  · exact ip4_call_trace_granted entry cursor frame sp state endpoint direction native
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]; omega
  · simpa [v,ip4Setup,movePC] using preserved.1
  · simpa [v,ip4Setup,movePC] using preserved.2
  · exact uf.oldEntries entry ptr
  · exact ip4_input_row entry frame sp endpoint

theorem ip6_call_frame_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 25 s) (frame : StackFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (state : s.regs.rbx = initial.regs.rdi) (endpoint : s.regs.rbp = initial.regs.rsi)
    (direction : s.flags.df = false) :
    ∃ t events, Replay g initial.rip (continuation initial) s events t ∧
      AllGranted g initial events ∧ events.length ≤ 6506 ∧ Cursor initial.rip 31 t ∧ IPDone initial s t true := by
  let v := ip6Setup initial s
  let u := linked v initial.rip 30 (entrySetTarget initial.rip)
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (ip6_registers initial s).2.2.2.2.2.trans sp
  have vf : StackFrame initial v.mem := by simpa [v,ip6Setup,movePC] using frame
  have uf : StackFrame initial u.mem := StackFrame.linked entry vf vsp 30 (entrySetTarget initial.rip)
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by simp only [u,linked,Regs.set,vsp]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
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
  refine ⟨t,_,path,?_,?_,endCursor,⟨frame',restored,bx,bp,r15,df,?_,?_,result,?_,?_,⟨child,native⟩⟩⟩
  · exact ip6_call_trace_granted entry cursor frame sp state endpoint direction native
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]; omega
  · simpa [v,ip6Setup,movePC] using preserved.1
  · simpa [v,ip6Setup,movePC] using preserved.2
  · exact uf.oldEntries entry ptr
  · exact ip6_input_row entry frame sp endpoint


theorem unknown_execution_granted {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (not4 : family initial ≠ 4#64) (not6 : family initial ≠ 6#64) :
    ∃ t events, Completed g initial t events ∧ AllGranted g initial events ∧ events.length ≤ 40 ∧ t.regs.rax = 0#64 ∧
      t.regs.rsp = initial.regs.rsp+8#64 ∧ keptABI initial t ∧ StackFrame initial t.mem := by
  obtain ⟨u,pro,cu,_,bp,sp,acc,frame,words,_⟩ := prologue entry
  have endpoint : u.regs.rbp = (endpointRegion initial).base := by simpa [endpointRegion] using bp
  obtain ⟨dispatch,atBranch⟩ := family_dispatch entry cu endpoint frame
  have branch := family_branch_other entry atBranch not4
  let v := (familyCompared initial u).setRip (sitePC initial.rip 23)
  have vc : Cursor initial.rip 23 v := ⟨atBranch.loaded,atBranch.live,rfl⟩
  have value : v.regs.rax = family initial := by simp [v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set]
  obtain ⟨compare,atSix⟩ := family6_compare entry vc value
  have unknown := family_branch_unknown entry atSix not6
  let s := (family6Compared initial v).setRip (sitePC initial.rip 51)
  have sc : Cursor initial.rip 51 s := ⟨atSix.loaded,atSix.live,rfl⟩
  have sf : StackFrame initial s.mem := by
    simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip] using frame
  have stack : s.regs.rsp = initial.regs.rsp-72#64 := by
    simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using sp
  have saved : ∀ j < 6, s.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]! := by
    simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip] using words
  have zero : s.regs.r15 = 0#64 := by
    simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using acc
  obtain ⟨t,tail,pc,live,rsp,abi,mem,rax⟩ := finish_from_result entry sc stack saved (sf.returnWord entry)
  have path := pro.append (dispatch.append (branch.append (compare.append (unknown.append tail))))
  refine ⟨t,_,⟨path,pc,live⟩,?_,?_,rax.trans zero,rsp,abi,?_⟩
  · apply AllGranted.append (prologue_granted entry)
    apply AllGranted.append (dispatch_granted entry)
    have branches := marked_list_granted entry [12,23,24,51]
    simpa using branches.append (finish_granted entry)
  · simp [prologueEvents,saveTrace,finishTrace,restoreTrace]
  · rwa [mem]


theorem ip4_zero_finish_granted {g : Grants} {initial before after : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 19 after) (ip : IPDone initial before after false)
    (sp : before.regs.rsp = initial.regs.rsp-72#64)
    (endpoint : before.regs.rbp = initial.regs.rsi) (acc : before.regs.r15 = 0#64)
    (words : ∀ j < 6, before.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!)
    (ret : before.mem.readSize .q initial.regs.rsp = continuation initial) (zero : port initial = 0#64) :
    ∃ t events, Replay g initial.rip (continuation initial) after events t ∧ AllGranted g initial events ∧ events.length ≤ 30 ∧
      t.rip = continuation initial ∧ t.ms = none ∧ t.regs.rsp = initial.regs.rsp+8#64 ∧
      keptABI initial t ∧ t.mem = after.mem ∧
      t.regs.rax = Discv5.EntrySet.X86_64.returnCode (afterAddress initial false).1 := by
  let a := ip4PortSetup initial after
  let p := portTested initial a
  let q := p.setRip (sitePC initial.rip 51)
  obtain ⟨setup,atPort⟩ := ip4_port_setup entry cursor
  have ptr : a.regs.rbp = (endpointRegion initial).base := by
    simp [a,ip4PortSetup,recordResult,movePC,Regs.set,ip.endpoint,endpoint,endpointRegion]
  have frame : PostFrame initial a.mem := by simpa [a,ip4_port_memory] using ip.frame
  obtain ⟨read,atTest⟩ := port_read entry atPort ptr frame
  obtain ⟨test,atBranch⟩ := port_test entry atTest
  have branch := port_zero_branch entry atBranch zero
  have atFinish : Cursor initial.rip 51 q := ⟨atBranch.loaded,atBranch.live,rfl⟩
  have stack : q.regs.rsp = initial.regs.rsp-72#64 := by
    simp [q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip,Regs.set,ip.sp,sp]
  have saved : ∀ j < 6, q.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]! := by
    intro j fit
    simpa [q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip] using
      (ip.saved j fit).trans (words j fit)
  have returnWord : q.mem.readSize .q initial.regs.rsp = continuation initial := by
    simpa [q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip] using ip.returnWord.trans ret
  have status : q.regs.r15 = Discv5.EntrySet.X86_64.returnCode (afterAddress initial false).1 := by
    simp [q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip,Regs.set,
      ip.accumulator,acc,ip.status]
  obtain ⟨t,tail,pc,live,rsp,abi,mem,rax⟩ := finish_from_result entry atFinish stack saved returnWord
  have path := setup.append (read.append (test.append (branch.append tail)))
  refine ⟨t,_,path,?_,?_,pc,live,rsp,abi,?_,rax.trans status⟩
  · apply AllGranted.append (marked_list_granted entry [19,20,21,22])
    have readGrant : AllGranted g initial [.caller ⟨sitePC initial.rip 34,4,
        some ((endpointRegion initial).base,8),none⟩] := by
      intro e member
      simp only [List.mem_singleton] at member
      subst e
      simpa using endpoint_word_granted entry (i := 34) (off := 0) (Or.inr rfl) (Or.inl rfl)
    apply AllGranted.append readGrant
    have branches := marked_list_granted entry [35,36,51]
    simpa using branches.append (finish_granted entry)
  · simp [finishTrace,restoreTrace]
  · simpa [q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip] using mem

theorem ip6_zero_finish_granted {g : Grants} {initial before after : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 31 after) (ip : IPDone initial before after true)
    (sp : before.regs.rsp = initial.regs.rsp-72#64)
    (endpoint : before.regs.rbp = initial.regs.rsi) (acc : before.regs.r15 = 0#64)
    (words : ∀ j < 6, before.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!)
    (ret : before.mem.readSize .q initial.regs.rsp = continuation initial) (zero : port initial = 0#64) :
    ∃ t events, Replay g initial.rip (continuation initial) after events t ∧ AllGranted g initial events ∧ events.length ≤ 30 ∧
      t.rip = continuation initial ∧ t.ms = none ∧ t.regs.rsp = initial.regs.rsp+8#64 ∧
      keptABI initial t ∧ t.mem = after.mem ∧
      t.regs.rax = Discv5.EntrySet.X86_64.returnCode (afterAddress initial true).1 := by
  let a := ip6PortSetup initial after
  let p := portTested initial a
  let q := p.setRip (sitePC initial.rip 51)
  obtain ⟨setup,atPort⟩ := ip6_port_setup entry cursor
  have ptr : a.regs.rbp = (endpointRegion initial).base := by
    simp [a,ip6PortSetup,recordResult,movePC,Regs.set,ip.endpoint,endpoint,endpointRegion]
  have frame : PostFrame initial a.mem := by simpa [a,ip6_port_memory] using ip.frame
  obtain ⟨read,atTest⟩ := port_read entry atPort ptr frame
  obtain ⟨test,atBranch⟩ := port_test entry atTest
  have branch := port_zero_branch entry atBranch zero
  have atFinish : Cursor initial.rip 51 q := ⟨atBranch.loaded,atBranch.live,rfl⟩
  have stack : q.regs.rsp = initial.regs.rsp-72#64 := by
    simp [q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip,Regs.set,ip.sp,sp]
  have saved : ∀ j < 6, q.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]! := by
    intro j fit
    simpa [q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip] using
      (ip.saved j fit).trans (words j fit)
  have returnWord : q.mem.readSize .q initial.regs.rsp = continuation initial := by
    simpa [q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip] using ip.returnWord.trans ret
  have status : q.regs.r15 = Discv5.EntrySet.X86_64.returnCode (afterAddress initial true).1 := by
    simp [q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip,Regs.set,
      ip.accumulator,acc,ip.status]
  obtain ⟨t,tail,pc,live,rsp,abi,mem,rax⟩ := finish_from_result entry atFinish stack saved returnWord
  have path := setup.append (read.append (test.append (branch.append tail)))
  refine ⟨t,_,path,?_,?_,pc,live,rsp,abi,?_,rax.trans status⟩
  · apply AllGranted.append (marked_list_granted entry [31,32,33])
    have readGrant : AllGranted g initial [.caller ⟨sitePC initial.rip 34,4,
        some ((endpointRegion initial).base,8),none⟩] := by
      intro e member
      simp only [List.mem_singleton] at member
      subst e
      simpa using endpoint_word_granted entry (i := 34) (off := 0) (Or.inr rfl) (Or.inl rfl)
    apply AllGranted.append readGrant
    have branches := marked_list_granted entry [35,36,51]
    simpa using branches.append (finish_granted entry)
  · simp [finishTrace,restoreTrace]
  · simpa [q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip] using mem



theorem zero_path_granted {g : Grants} {initial finish : Cpu} {events : List Event}
    (entry : Entry g initial) (v6 : Bool) (known : family initial = if v6 then 6#64 else 4#64)
    (zero : port initial = 0#64) (done : Completed g initial finish events) :
    AllGranted g initial events := by
  have beginPath : ∃ before trace, Replay g initial.rip (continuation initial) initial trace before ∧
      AllGranted g initial trace ∧ StartIP initial before v6 := by
    cases v6
    · exact start_ip4_granted entry known
    · exact start_ip6_granted entry known
  obtain ⟨before,beginEvents,beginRun,beginGrant,start⟩ := beginPath
  have firstPath : ∃ after trace, Replay g initial.rip (continuation initial) before trace after ∧
      AllGranted g initial trace ∧ trace.length ≤ 6506 ∧
      Cursor initial.rip (if v6 then 31 else 19) after ∧ IPDone initial before after v6 := by
    cases v6
    · exact ip4_call_frame_granted entry start.cursor start.frame start.sp start.state start.endpoint start.direction
    · exact ip6_call_frame_granted entry start.cursor start.frame start.sp start.state start.endpoint start.direction
  obtain ⟨after,firstEvents,firstRun,firstGrant,_,firstCursor,ip⟩ := firstPath
  have suffix : ∃ t trace, Replay g initial.rip (continuation initial) after trace t ∧
      AllGranted g initial trace ∧ trace.length ≤ 30 ∧ t.rip = continuation initial ∧ t.ms = none ∧
      t.regs.rsp = initial.regs.rsp+8#64 ∧ keptABI initial t ∧ t.mem = after.mem ∧
      t.regs.rax = Discv5.EntrySet.X86_64.returnCode (afterAddress initial v6).1 := by
    cases v6
    · exact ip4_zero_finish_granted entry firstCursor ip start.sp start.endpoint start.accumulator start.saved start.returnWord zero
    · exact ip6_zero_finish_granted entry firstCursor ip start.sp start.endpoint start.accumulator start.saved start.returnWord zero
  obtain ⟨last,tail,run,tailGrant,_,pc,live,_,_,_,_⟩ := suffix
  have constructed : Completed g initial last (beginEvents ++ (firstEvents ++ tail)) :=
    ⟨beginRun.append (firstRun.append run),pc,live⟩
  have eq := (completed_unique entry constructed done).2
  rw [← eq]
  exact beginGrant.append (firstGrant.append tailGrant)

theorem unknown_path_granted {g : Grants} {initial finish : Cpu} {events : List Event}
    (entry : Entry g initial) (not4 : family initial ≠ 4#64) (not6 : family initial ≠ 6#64)
    (done : Completed g initial finish events) : AllGranted g initial events := by
  obtain ⟨last,trace,constructed,grant,_,_,_,_,_⟩ := unknown_execution_granted entry not4 not6
  have eq := (completed_unique entry constructed done).2
  rwa [← eq]

theorem ip4_store_port_granted {g : Grants} {initial before after : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 19 after) (ip : IPDone initial before after false)
    (sp : before.regs.rsp = initial.regs.rsp-72#64) (state : before.regs.rbx = initial.regs.rdi)
    (endpoint : before.regs.rbp = initial.regs.rsi) (direction : before.flags.df = false)
    (acc : before.regs.r15 = 0#64)
    (words : ∀ j < 6, before.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!)
    (ret : before.mem.readSize .q initial.regs.rsp = continuation initial) (nonzero : port initial ≠ 0#64) :
    ∃ t events, Replay g initial.rip (continuation initial) after events t ∧ AllGranted g initial events ∧ events.length ≤ 100 ∧
      StoredPort initial before after t false := by
  let a := ip4PortSetup initial after
  let p := portTested initial a
  let q := p.setRip (sitePC initial.rip 37)
  let w := widthSelected initial q
  obtain ⟨setup,atPort⟩ := ip4_port_setup entry cursor
  have ptr : a.regs.rbp = (endpointRegion initial).base := by
    simp [a,ip4PortSetup,recordResult,movePC,Regs.set,ip.endpoint,endpoint,endpointRegion]
  have frame : PostFrame initial a.mem := by simpa [a,ip4_port_memory] using ip.frame
  obtain ⟨read,atTest⟩ := port_read entry atPort ptr frame
  obtain ⟨test,atBranch⟩ := port_test entry atTest
  have branch := port_nonzero_branch entry atBranch nonzero
  have atWidth : Cursor initial.rip 37 q := ⟨atBranch.loaded,atBranch.live,rfl⟩
  obtain ⟨choose,atStore⟩ := port_width_setup entry atWidth
  have wsp : w.regs.rsp = initial.regs.rsp-72#64 := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip,Regs.set,ip.sp,sp]
  have wstate : w.regs.rbx = initial.regs.rdi := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip,Regs.set,ip.state,state]
  have wvalue : w.regs.rsi = port initial := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,movePC,Cpu.setRip,Regs.set]
  have wselected : w.regs.r14 = portWidth (port initial) := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,movePC,Cpu.setRip,Regs.set]
  have wwidth : w.regs.r14.toNat ≤ 8 := by
    rw [wselected]; unfold portWidth; split <;> decide
  have wframe : PostFrame initial w.mem := by
    simpa [w,widthSelected,widthCompared,q,p,portTested,portLoaded,movePC,Cpu.setRip] using frame
  have wkey : w.regs.r12 = initial.rip-3720#64 := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip,Regs.set]
  have wlen : w.regs.r13 = 3#64 := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip,Regs.set]
  have wdir : w.flags.df = false := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip,
      Flags.sub,Flags.logic,Flags.fromResult,ip.direction,direction]
  have wstatus : w.regs.r15 = Discv5.EntrySet.X86_64.returnCode (afterAddress initial false).1 := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip,Regs.set,
      ip.accumulator,acc,ip.status]
  have wsaved : ∀ j < 6, w.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]! := by
    intro j fit
    simpa [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip] using
      (ip.saved j fit).trans (words j fit)
  have wret : w.mem.readSize .q initial.regs.rsp = continuation initial := by
    simpa [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip] using ip.returnWord.trans ret
  obtain ⟨t,child,call,_,pc,live,restored,bound,native⟩ := linked_store_call entry atStore wframe wsp wwidth
  have regs := store_preserves_registers entry atStore wframe wsp wwidth native
  have tframe := store_preserves_postFrame entry atStore wframe wsp wwidth native
  have tsp : t.regs.rsp = initial.regs.rsp-72#64 := restored.trans wsp
  have here : t.rip = sitePC initial.rip 44 := by rw [pc,site_add _ 43 44 (5#64) (by decide)]
  have tc : Cursor initial.rip 44 t := ⟨caller_image_after_first entry tframe,live,here⟩
  have value := udp_row_after_store entry atStore wframe wsp wwidth wvalue wselected wstate wkey wlen nonzero restored native
  have table := store_preserves_table entry atStore wframe wsp wwidth native
  have path := setup.append (read.append (test.append (branch.append (choose.append call))))
  refine ⟨t,_,path,?_,?_,⟨tc,tframe,tsp,regs.1.trans wstate,regs.2.2.2.2.2.2.trans wdir,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · apply AllGranted.append (marked_list_granted entry [19,20,21,22])
    have readGrant : AllGranted g initial [.caller ⟨sitePC initial.rip 34,4,
        some ((endpointRegion initial).base,8),none⟩] := by
      intro e member
      simp only [List.mem_singleton] at member
      subst e
      simpa using endpoint_word_granted entry (i := 34) (off := 0) (Or.inr rfl) (Or.inl rfl)
    apply AllGranted.append readGrant
    have branches := marked_list_granted entry [35,36,37,38,39,40]
    have storeGrant := store_call_trace_granted entry atStore wframe wsp wwidth native
    simpa using branches.append storeGrant
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]; omega
  · have : t.regs.r12 = initial.rip-3720#64 := regs.2.2.1.trans wkey
    rw [this]; simp [literalRegion,expectedUDP]; simp [BitVec.sub_eq_add_neg]
  · rw [regs.2.2.2.1,wlen]; decide
  · rw [regs.2.2.2.2.1]; exact wwidth
  · exact value
  · exact regs.2.2.2.2.2.1.trans wstatus
  · intro j fit
    exact (store_preserves_saved entry atStore wframe wsp wwidth native fit).trans (wsaved j fit)
  · exact (store_preserves_return entry atStore wframe wsp wwidth native).trans wret
  · intro addr hit
    simpa [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip] using table addr hit

theorem ip6_store_port_granted {g : Grants} {initial before after : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 31 after) (ip : IPDone initial before after true)
    (sp : before.regs.rsp = initial.regs.rsp-72#64) (state : before.regs.rbx = initial.regs.rdi)
    (endpoint : before.regs.rbp = initial.regs.rsi) (direction : before.flags.df = false)
    (acc : before.regs.r15 = 0#64)
    (words : ∀ j < 6, before.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!)
    (ret : before.mem.readSize .q initial.regs.rsp = continuation initial) (nonzero : port initial ≠ 0#64) :
    ∃ t events, Replay g initial.rip (continuation initial) after events t ∧ AllGranted g initial events ∧ events.length ≤ 100 ∧
      StoredPort initial before after t true := by
  let a := ip6PortSetup initial after
  let p := portTested initial a
  let q := p.setRip (sitePC initial.rip 37)
  let w := widthSelected initial q
  obtain ⟨setup,atPort⟩ := ip6_port_setup entry cursor
  have ptr : a.regs.rbp = (endpointRegion initial).base := by
    simp [a,ip6PortSetup,recordResult,movePC,Regs.set,ip.endpoint,endpoint,endpointRegion]
  have frame : PostFrame initial a.mem := by simpa [a,ip6_port_memory] using ip.frame
  obtain ⟨read,atTest⟩ := port_read entry atPort ptr frame
  obtain ⟨test,atBranch⟩ := port_test entry atTest
  have branch := port_nonzero_branch entry atBranch nonzero
  have atWidth : Cursor initial.rip 37 q := ⟨atBranch.loaded,atBranch.live,rfl⟩
  obtain ⟨choose,atStore⟩ := port_width_setup entry atWidth
  have wsp : w.regs.rsp = initial.regs.rsp-72#64 := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip,Regs.set,ip.sp,sp]
  have wstate : w.regs.rbx = initial.regs.rdi := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip,Regs.set,ip.state,state]
  have wvalue : w.regs.rsi = port initial := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,movePC,Cpu.setRip,Regs.set]
  have wselected : w.regs.r14 = portWidth (port initial) := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,movePC,Cpu.setRip,Regs.set]
  have wwidth : w.regs.r14.toNat ≤ 8 := by
    rw [wselected]; unfold portWidth; split <;> decide
  have wframe : PostFrame initial w.mem := by
    simpa [w,widthSelected,widthCompared,q,p,portTested,portLoaded,movePC,Cpu.setRip] using frame
  have wkey : w.regs.r12 = initial.rip-3712#64 := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip,Regs.set]
  have wlen : w.regs.r13 = 4#64 := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip,Regs.set]
  have wdir : w.flags.df = false := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip,
      Flags.sub,Flags.logic,Flags.fromResult,ip.direction,direction]
  have wstatus : w.regs.r15 = Discv5.EntrySet.X86_64.returnCode (afterAddress initial true).1 := by
    simp [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip,Regs.set,
      ip.accumulator,acc,ip.status]
  have wsaved : ∀ j < 6, w.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]! := by
    intro j fit
    simpa [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip] using
      (ip.saved j fit).trans (words j fit)
  have wret : w.mem.readSize .q initial.regs.rsp = continuation initial := by
    simpa [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip] using ip.returnWord.trans ret
  obtain ⟨t,child,call,_,pc,live,restored,bound,native⟩ := linked_store_call entry atStore wframe wsp wwidth
  have regs := store_preserves_registers entry atStore wframe wsp wwidth native
  have tframe := store_preserves_postFrame entry atStore wframe wsp wwidth native
  have tsp : t.regs.rsp = initial.regs.rsp-72#64 := restored.trans wsp
  have here : t.rip = sitePC initial.rip 44 := by rw [pc,site_add _ 43 44 (5#64) (by decide)]
  have tc : Cursor initial.rip 44 t := ⟨caller_image_after_first entry tframe,live,here⟩
  have value := udp6_row_after_store entry atStore wframe wsp wwidth wvalue wselected wstate wkey wlen nonzero restored native
  have table := store_preserves_table entry atStore wframe wsp wwidth native
  have path := setup.append (read.append (test.append (branch.append (choose.append call))))
  refine ⟨t,_,path,?_,?_,⟨tc,tframe,tsp,regs.1.trans wstate,regs.2.2.2.2.2.2.trans wdir,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · apply AllGranted.append (marked_list_granted entry [31,32,33])
    have readGrant : AllGranted g initial [.caller ⟨sitePC initial.rip 34,4,
        some ((endpointRegion initial).base,8),none⟩] := by
      intro e member
      simp only [List.mem_singleton] at member
      subst e
      simpa using endpoint_word_granted entry (i := 34) (off := 0) (Or.inr rfl) (Or.inl rfl)
    apply AllGranted.append readGrant
    have branches := marked_list_granted entry [35,36,37,38,39,40]
    have storeGrant := store_call_trace_granted entry atStore wframe wsp wwidth native
    simpa using branches.append storeGrant
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]; omega
  · have : t.regs.r12 = initial.rip-3712#64 := regs.2.2.1.trans wkey
    rw [this]; simp [literalRegion,expectedUDP6]; simp [BitVec.sub_eq_add_neg]
  · rw [regs.2.2.2.1,wlen]; decide
  · rw [regs.2.2.2.2.1]; exact wwidth
  · exact value
  · exact regs.2.2.2.2.2.1.trans wstatus
  · intro j fit
    exact (store_preserves_saved entry atStore wframe wsp wwidth native fit).trans (wsaved j fit)
  · exact (store_preserves_return entry atStore wframe wsp wwidth native).trans wret
  · intro addr hit
    simpa [w,widthSelected,widthCompared,q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip] using table addr hit


theorem udp_call_granted {g : Grants} {initial before after stored : Cpu} {v6 : Bool}
    (entry : Entry g initial) (ip : IPDone initial before after v6)
    (ready : Discv5.EntrySet.X86_64.Entry g (firstLinked initial before v6))
    (firstPtr : (firstLinked initial before v6).regs.rdi = initial.regs.rdi)
    (port : StoredPort initial before after stored v6) :
    ∃ t events, Replay g initial.rip (continuation initial) stored events t ∧
      AllGranted g initial events ∧ events.length ≤ 6506 ∧ UDPDone initial stored t v6 := by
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
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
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
  refine ⟨t,_,path,?_,?_,⟨atNext,frame,restored.trans port.sp,r15.trans port.status,status,?_,?_,result,old,⟨child,native⟩⟩⟩
  · have nextReady := second_ready_after_first entry port.cursor port.frame port.sp port.state port.direction member key keyLen bounds port.width ready firstResult firstPtr same
    exact udp_call_trace_granted entry port.sp port.state member key keyLen port.width nextReady native
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]; omega
  · intro j fit
    exact (preserved.1 j fit).trans (port.saved j fit)
  · exact preserved.2.trans port.returnWord

theorem udp_finish_granted {g : Grants} {initial stored after : Cpu} {v6 : Bool}
    (entry : Entry g initial) (done : UDPDone initial stored after v6) :
    ∃ t events, Replay g initial.rip (continuation initial) after events t ∧ AllGranted g initial events ∧ events.length ≤ 20 ∧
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
  refine ⟨t,_,path,?_,?_,pc,live,rsp,abi,?_,rax.trans status⟩
  · have branches := marked_list_granted entry [50,51]
    simpa using branches.append (finish_granted entry)
  · simp [finishTrace,restoreTrace]
  · simpa [u,recordResult] using mem



theorem nonzero_path_granted {g : Grants} {initial finish : Cpu} {events : List Event}
    (entry : Entry g initial) (v6 : Bool) (known : family initial = if v6 then 6#64 else 4#64)
    (nonzero : port initial ≠ 0#64) (done : Completed g initial finish events) :
    AllGranted g initial events := by
  have beginPath : ∃ s events, Replay g initial.rip (continuation initial) initial events s ∧ AllGranted g initial events ∧ StartIP initial s v6 := by
    cases v6
    · exact start_ip4_granted entry known
    · exact start_ip6_granted entry known
  obtain ⟨before,beginEvents,beginRun,beginGrant,start⟩ := beginPath
  have firstPath : ∃ after events, Replay g initial.rip (continuation initial) before events after ∧
      AllGranted g initial events ∧ events.length ≤ 6506 ∧ Cursor initial.rip (if v6 then 31 else 19) after ∧ IPDone initial before after v6 := by
    cases v6
    · exact ip4_call_frame_granted entry start.cursor start.frame start.sp start.state start.endpoint start.direction
    · exact ip6_call_frame_granted entry start.cursor start.frame start.sp start.state start.endpoint start.direction
  obtain ⟨after,firstEvents,firstRun,firstGrant,firstBound,firstCursor,ip⟩ := firstPath
  have ready : Discv5.EntrySet.X86_64.Entry g (firstLinked initial before v6) := by
    cases v6
    · exact ip4_first_child_ready entry start.cursor start.frame start.sp start.state start.endpoint start.direction
    · exact ip6_first_child_ready entry start.cursor start.frame start.sp start.state start.endpoint start.direction
  have firstPtr : (firstLinked initial before v6).regs.rdi = initial.regs.rdi := by
    cases v6 <;> simp [firstLinked,linked,ip4Setup,ip6Setup,movePC,Regs.set,start.state]
  have encoder : ∃ stored trace, Replay g initial.rip (continuation initial) after trace stored ∧
      AllGranted g initial trace ∧ trace.length ≤ 100 ∧ StoredPort initial before after stored v6 := by
    cases v6
    · exact ip4_store_port_granted entry firstCursor ip start.sp start.state start.endpoint start.direction
        start.accumulator start.saved start.returnWord nonzero
    · exact ip6_store_port_granted entry firstCursor ip start.sp start.state start.endpoint start.direction
        start.accumulator start.saved start.returnWord nonzero
  obtain ⟨stored,storeEvents,storeRun,storeGrant,_,port⟩ := encoder
  obtain ⟨updated,udpEvents,udpRun,udpGrant,_,udp⟩ := udp_call_granted entry ip ready firstPtr port
  obtain ⟨last,tail,finishRun,tailGrant,_,pc,live,_,_,_,_⟩ := udp_finish_granted entry udp
  have constructed : Completed g initial last
      (beginEvents ++ (firstEvents ++ (storeEvents ++ (udpEvents ++ tail)))) :=
    ⟨beginRun.append (firstRun.append (storeRun.append (udpRun.append finishRun))),pc,live⟩
  have eq := (completed_unique entry constructed done).2
  rw [← eq]
  exact beginGrant.append (firstGrant.append (storeGrant.append (udpGrant.append tailGrant)))

theorem completed_granted {g : Grants} {initial finish : Cpu} {events : List Event}
    (entry : Entry g initial) (done : Completed g initial finish events) : AllGranted g initial events := by
  by_cases four : family initial = 4#64
  · by_cases zero : port initial = 0#64
    · exact zero_path_granted entry false four zero done
    · exact nonzero_path_granted entry false four zero done
  · by_cases six : family initial = 6#64
    · by_cases zero : port initial = 0#64
      · exact zero_path_granted entry true six zero done
      · exact nonzero_path_granted entry true six zero done
    · exact unknown_path_granted entry four six done


theorem PeerSafeRun.extension {base stop a : Val} {s t u : Cpu} {n m : Nat}
    (full : PeerSafeRun base stop a s n t) (candidate : NativeRun base stop s m u)
    (finished : t.rip = stop) : ∃ k, PeerSafeRun base stop a u k t ∧ m+k=n := by
  induction full generalizing m u with
  | done =>
    cases candidate with
    | done => exact ⟨0,.done _,rfl⟩
    | next running _ _ => exact (running finished).elim
  | @next state final n i running live fetched safe rest ih =>
    cases candidate with
    | done => exact ⟨_,.next i running live fetched safe rest,by simp⟩
    | next _ step tail =>
      have eq := (NativeStep.step i live fetched).deterministic step
      cases eq
      obtain ⟨k,following,count⟩ := ih tail finished
      exact ⟨k,following,by omega⟩

theorem completed_peer_suffix {g : Grants} {initial finish mid : Cpu} {events : List Event}
    {a : Val} {b : BitVec 8} {n : Nat} (entry : Entry g initial)
    (done : Completed g initial finish events)
    (prior : NativeRun initial.rip (continuation initial) initial n mid)
    (outside : PeerOutside initial a) :
    ∃ k patchedFinish, NativeRun initial.rip (continuation initial)
        {mid with mem := mid.mem.write a b} k patchedFinish ∧
      n+k = events.length ∧ patchedFinish = {finish with mem := patchedFinish.mem} ∧
      PeerReadEq patchedFinish.mem (finish.mem.write a b) := by
  have safe := granted_replay entry outside done.1 entry.directionClear (completed_granted entry done)
  obtain ⟨k,suffix,count⟩ := safe.extension prior done.2.1
  obtain ⟨patchedFinish,run,regs,memory⟩ := suffix.peer (patched := {mid with mem := mid.mem.write a b}) (b := b) (outside_code_away entry outside) rfl (fun _ => rfl)
  exact ⟨k,patchedFinish,run,count,regs,memory⟩

end Discv5.SetEndpoint.X86_64
