import Proofs.Discv5SetEndpointX86_64PublicUDP

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem start_ip4_exact {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (family4 : family initial = 4#64) :
    ∃ s, Replay g initial.rip (continuation initial) initial (prologueEvents initial ++ ([.caller ⟨sitePC initial.rip 10,4,some ((endpointRegion initial).base+8#64,8),none⟩, marked initial.rip 11] ++ ([marked initial.rip 12]))) s ∧ StartIP initial s false := by
  obtain ⟨u,pro,cu,bx,bp,sp,acc,frame,words,df⟩ := prologue entry
  have endpoint : u.regs.rbp = (endpointRegion initial).base := by simpa [endpointRegion] using bp
  obtain ⟨dispatch,atBranch⟩ := family_dispatch entry cu endpoint frame
  have branch := family_branch_four entry atBranch family4
  let s := (familyCompared initial u).setRip (sitePC initial.rip 13)
  have sc : Cursor initial.rip 13 s := ⟨atBranch.loaded,atBranch.live,rfl⟩
  have sf : StackFrame initial s.mem := by simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip] using frame
  have path := pro.append (dispatch.append branch)
  refine ⟨s,path,⟨sc,sf,?_,?_,?_,?_,?_,?_,sf.returnWord entry⟩⟩
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using sp
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using bx
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using bp
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set,Flags.sub,Flags.fromResult,df] using entry.directionClear
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using acc
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip] using words

theorem start_ip6_exact {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (family6 : family initial = 6#64) :
    ∃ s, Replay g initial.rip (continuation initial) initial (prologueEvents initial ++ ([.caller ⟨sitePC initial.rip 10,4,some ((endpointRegion initial).base+8#64,8),none⟩, marked initial.rip 11] ++ ([marked initial.rip 12] ++ ([marked initial.rip 23] ++ [marked initial.rip 24])))) s ∧ StartIP initial s true := by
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
  refine ⟨s,path,⟨sc,sf,?_,?_,?_,?_,?_,?_,sf.returnWord entry⟩⟩
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using sp
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using bx
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using bp
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set,Flags.sub,Flags.fromResult,df] using entry.directionClear
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using acc
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip] using words


theorem ip4_call_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 13 s) (frame : StackFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (state : s.regs.rbx = initial.regs.rdi) (endpoint : s.regs.rbp = initial.regs.rsi)
    (direction : s.flags.df = false) :
    ∃ (t : Cpu) (child : List Discv5.EntrySet.X86_64.Event), Replay g initial.rip (continuation initial) s
      ([13,14,15,16,17].map (marked initial.rip) ++ [.caller ⟨sitePC initial.rip 18,5,none,some (s.regs.rsp-8#64,8)⟩] ++ child.map Event.entrySet) t ∧
      Cursor initial.rip 19 t ∧ IPDone initial s t false ∧
      Discv5.EntrySet.X86_64.Completed (firstLinked initial s false) t child := by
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
  refine ⟨t,child,path,endCursor,⟨frame',restored,bx,bp,r15,df,?_,?_,result,?_,?_,⟨child,native⟩⟩,native⟩
  · simpa [v,ip4Setup,movePC] using preserved.1
  · simpa [v,ip4Setup,movePC] using preserved.2
  · exact uf.oldEntries entry ptr
  · exact ip4_input_row entry frame sp endpoint

theorem ip6_call_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 25 s) (frame : StackFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (state : s.regs.rbx = initial.regs.rdi) (endpoint : s.regs.rbp = initial.regs.rsi)
    (direction : s.flags.df = false) :
    ∃ (t : Cpu) (child : List Discv5.EntrySet.X86_64.Event), Replay g initial.rip (continuation initial) s
      ([25,26,27,28,29].map (marked initial.rip) ++ [.caller ⟨sitePC initial.rip 30,5,none,some (s.regs.rsp-8#64,8)⟩] ++ child.map Event.entrySet) t ∧
      Cursor initial.rip 31 t ∧ IPDone initial s t true ∧
      Discv5.EntrySet.X86_64.Completed (firstLinked initial s true) t child := by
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
  refine ⟨t,child,path,endCursor,⟨frame',restored,bx,bp,r15,df,?_,?_,result,?_,?_,⟨child,native⟩⟩,native⟩
  · simpa [v,ip6Setup,movePC] using preserved.1
  · simpa [v,ip6Setup,movePC] using preserved.2
  · exact uf.oldEntries entry ptr
  · exact ip6_input_row entry frame sp endpoint


theorem ip4_zero_exact {g : Grants} {initial before after : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 19 after) (ip : IPDone initial before after false)
    (sp : before.regs.rsp = initial.regs.rsp-72#64)
    (endpoint : before.regs.rbp = initial.regs.rsi) (acc : before.regs.r15 = 0#64)
    (words : ∀ j < 6, before.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!)
    (ret : before.mem.readSize .q initial.regs.rsp = continuation initial) (zero : port initial = 0#64) :
    ∃ t, Replay g initial.rip (continuation initial) after ([19,20,21,22].map (marked initial.rip) ++ [.caller ⟨sitePC initial.rip 34,4,some ((endpointRegion initial).base,8),none⟩] ++ [marked initial.rip 35, marked initial.rip 36,marked initial.rip 51] ++ finishTrace initial) t ∧
      t.rip = continuation initial ∧ t.ms = none := by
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
  refine ⟨t,?_,pc,live⟩
  simpa [List.append_assoc] using path

theorem ip6_zero_exact {g : Grants} {initial before after : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 31 after) (ip : IPDone initial before after true)
    (sp : before.regs.rsp = initial.regs.rsp-72#64)
    (endpoint : before.regs.rbp = initial.regs.rsi) (acc : before.regs.r15 = 0#64)
    (words : ∀ j < 6, before.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!)
    (ret : before.mem.readSize .q initial.regs.rsp = continuation initial) (zero : port initial = 0#64) :
    ∃ t, Replay g initial.rip (continuation initial) after ([31,32,33].map (marked initial.rip) ++ [.caller ⟨sitePC initial.rip 34,4,some ((endpointRegion initial).base,8),none⟩] ++ [marked initial.rip 35, marked initial.rip 36,marked initial.rip 51] ++ finishTrace initial) t ∧
      t.rip = continuation initial ∧ t.ms = none := by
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
  refine ⟨t,?_,pc,live⟩
  simpa [List.append_assoc] using path



def startTrace (s : Cpu) (v6 : Bool) : List Event :=
  prologueEvents s ++ ([.caller ⟨sitePC s.rip 10,4,some ((endpointRegion s).base+8#64,8),none⟩,
    marked s.rip 11] ++ ([marked s.rip 12] ++ if v6 then [marked s.rip 23] ++ [marked s.rip 24] else []))

def firstTrace (s before : Cpu) (v6 : Bool) (child : List Discv5.EntrySet.X86_64.Event) : List Event :=
  (if v6 then [25,26,27,28,29] else [13,14,15,16,17]).map (marked s.rip) ++
    [.caller ⟨sitePC s.rip (if v6 then 30 else 18),5,none,some (before.regs.rsp-8#64,8)⟩] ++ child.map Event.entrySet

def zeroTrace (s : Cpu) (v6 : Bool) : List Event :=
  (if v6 then [31,32,33] else [19,20,21,22]).map (marked s.rip) ++
    [.caller ⟨sitePC s.rip 34,4,some ((endpointRegion s).base,8),none⟩] ++
    [marked s.rip 35,marked s.rip 36,marked s.rip 51] ++ finishTrace s

theorem start_exact {g : Grants} {initial : Cpu} (entry : Entry g initial) (v6 : Bool)
    (known : family initial = if v6 then 6#64 else 4#64) :
    ∃ s, Replay g initial.rip (continuation initial) initial (startTrace initial v6) s ∧ StartIP initial s v6 := by
  cases v6
  · simpa [startTrace] using start_ip4_exact entry known
  · simpa [startTrace] using start_ip6_exact entry known

theorem first_exact {g : Grants} {initial before : Cpu} (entry : Entry g initial) (v6 : Bool)
    (start : StartIP initial before v6) :
    ∃ (t : Cpu) (child : List Discv5.EntrySet.X86_64.Event),
      Replay g initial.rip (continuation initial) before (firstTrace initial before v6 child) t ∧
      Cursor initial.rip (if v6 then 31 else 19) t ∧ IPDone initial before t v6 ∧
      Discv5.EntrySet.X86_64.Completed (firstLinked initial before v6) t child := by
  cases v6
  · simpa [firstTrace] using ip4_call_exact entry start.cursor start.frame start.sp start.state start.endpoint start.direction
  · simpa [firstTrace] using ip6_call_exact entry start.cursor start.frame start.sp start.state start.endpoint start.direction

theorem zero_exact {g : Grants} {initial before after : Cpu} (entry : Entry g initial) (v6 : Bool)
    (start : StartIP initial before v6) (cursor : Cursor initial.rip (if v6 then 31 else 19) after)
    (ip : IPDone initial before after v6) (zero : port initial = 0#64) :
    ∃ t, Replay g initial.rip (continuation initial) after (zeroTrace initial v6) t ∧
      t.rip = continuation initial ∧ t.ms = none := by
  cases v6
  · simpa [zeroTrace] using ip4_zero_exact entry cursor ip start.sp start.endpoint start.accumulator start.saved start.returnWord zero
  · simpa [zeroTrace] using ip6_zero_exact entry cursor ip start.sp start.endpoint start.accumulator start.saved start.returnWord zero

theorem startTrace_public {s u : Cpu} (same : IPPublic s u) (v6 : Bool) : startTrace s v6 = startTrace u v6 := by
  cases v6 <;> simp [startTrace,prologueEvents,saveTrace,saveAddress,endpointRegion,same.pc,same.sp,same.endpointPointer]

theorem zeroTrace_public {s u : Cpu} (same : IPPublic s u) (v6 : Bool) : zeroTrace s v6 = zeroTrace u v6 := by
  cases v6 <;> simp [zeroTrace,finishTrace,restoreTrace,restoreEvent,restoreAddress,endpointRegion,same.pc,same.sp,same.endpointPointer]

theorem firstTrace_public {s u a b : Cpu} (same : IPPublic s u) (v6 : Bool)
    (as : StartIP s a v6) (bs : StartIP u b v6) (child : List Discv5.EntrySet.X86_64.Event) :
    firstTrace s a v6 child = firstTrace u b v6 child := by
  simp [firstTrace,as.sp,bs.sp,same.pc,same.sp]

theorem zero_public_trace {g h : Grants} {s u t v : Cpu} {left right : List Event}
    (es : Entry g s) (eu : Entry h u) (same : SamePublic s u) (v6 : Bool)
    (sf : family s = if v6 then 6#64 else 4#64) (uf : family u = if v6 then 6#64 else 4#64)
    (sz : port s = 0#64) (uz : port u = 0#64)
    (one : Completed g s t left) (two : Completed h u v right) : left = right := by
  obtain ⟨a,startS,as⟩ := start_exact es v6 sf
  obtain ⟨b,startU,bs⟩ := start_exact eu v6 uf
  obtain ⟨x,childS,callS,cursorS,ax,nativeS⟩ := first_exact es v6 as
  obtain ⟨y,childU,callU,cursorU,by',nativeU⟩ := first_exact eu v6 bs
  have child := first_child_trace es eu same.inputs as bs ax by' nativeS nativeU
  subst childU
  obtain ⟨lastS,tailS,pcS,liveS⟩ := zero_exact es v6 as cursorS ax sz
  obtain ⟨lastU,tailU,pcU,liveU⟩ := zero_exact eu v6 bs cursorU by' uz
  have doneS : Completed g s lastS (startTrace s v6 ++ (firstTrace s a v6 childS ++ zeroTrace s v6)) :=
    ⟨startS.append (callS.append tailS),pcS,liveS⟩
  have doneU : Completed h u lastU (startTrace u v6 ++ (firstTrace u b v6 childS ++ zeroTrace u v6)) :=
    ⟨startU.append (callU.append tailU),pcU,liveU⟩
  have eqS := (completed_unique es one doneS).2
  have eqU := (completed_unique eu two doneU).2
  rw [eqS,eqU,startTrace_public same.inputs,firstTrace_public same.inputs v6 as bs,zeroTrace_public same.inputs]


def portBefore (initial after : Cpu) (v6 : Bool) : Cpu :=
  let a := if v6 then ip6PortSetup initial after else ip4PortSetup initial after
  widthSelected initial ((portTested initial a).setRip (sitePC initial.rip 37))

def storeLinked (initial after : Cpu) (v6 : Bool) : Cpu :=
  linked (storeSetup initial (portBefore initial after v6)) initial.rip 43 (storeBETarget initial.rip)

def storeTrace (s : Cpu) (v6 : Bool) (child : List Discv5.StoreBE.X86_64.Observation) : List Event :=
  (if v6 then [31,32,33] else [19,20,21,22]).map (marked s.rip) ++
    [.caller ⟨sitePC s.rip 34,4,some ((endpointRegion s).base,8),none⟩] ++
    [35,36,37,38,39,40,41,42].map (marked s.rip) ++
    [.caller ⟨sitePC s.rip 43,5,none,some (s.regs.rsp-72#64-8#64,8)⟩] ++ child.map Event.storeBE

theorem ip4_store_exact {g : Grants} {initial before after : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 19 after) (ip : IPDone initial before after false)
    (sp : before.regs.rsp = initial.regs.rsp-72#64) (state : before.regs.rbx = initial.regs.rdi)
    (endpoint : before.regs.rbp = initial.regs.rsi) (direction : before.flags.df = false)
    (acc : before.regs.r15 = 0#64)
    (words : ∀ j < 6, before.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!)
    (ret : before.mem.readSize .q initial.regs.rsp = continuation initial) (nonzero : port initial ≠ 0#64) :
    ∃ (t : Cpu) (child : List Discv5.StoreBE.X86_64.Observation),
      Replay g initial.rip (continuation initial) after (storeTrace initial false child) t ∧
      StoredPort initial before after t false ∧
      Discv5.StoreBE.X86_64.Entry (storeBETarget initial.rip) (storeLinked initial after false) ∧
      Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip) (storeLinked initial after false) t child := by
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
  refine ⟨t,child,?_,⟨tc,tframe,tsp,regs.1.trans wstate,regs.2.2.2.2.2.2.trans wdir,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · have rspEq : (widthSelected initial q).regs.rsp = initial.regs.rsp-72#64 := wsp
    simpa [storeTrace,List.append_assoc,rspEq] using path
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

  · simpa [storeLinked,portBefore] using linked_store_ready entry atStore wframe wsp wwidth
  · simpa [storeLinked,portBefore] using native

theorem ip6_store_exact {g : Grants} {initial before after : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 31 after) (ip : IPDone initial before after true)
    (sp : before.regs.rsp = initial.regs.rsp-72#64) (state : before.regs.rbx = initial.regs.rdi)
    (endpoint : before.regs.rbp = initial.regs.rsi) (direction : before.flags.df = false)
    (acc : before.regs.r15 = 0#64)
    (words : ∀ j < 6, before.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!)
    (ret : before.mem.readSize .q initial.regs.rsp = continuation initial) (nonzero : port initial ≠ 0#64) :
    ∃ (t : Cpu) (child : List Discv5.StoreBE.X86_64.Observation),
      Replay g initial.rip (continuation initial) after (storeTrace initial true child) t ∧
      StoredPort initial before after t true ∧
      Discv5.StoreBE.X86_64.Entry (storeBETarget initial.rip) (storeLinked initial after true) ∧
      Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip) (storeLinked initial after true) t child := by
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
  refine ⟨t,child,?_,⟨tc,tframe,tsp,regs.1.trans wstate,regs.2.2.2.2.2.2.trans wdir,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · have rspEq : (widthSelected initial q).regs.rsp = initial.regs.rsp-72#64 := wsp
    simpa [storeTrace,List.append_assoc,rspEq] using path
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

  · simpa [storeLinked,portBefore] using linked_store_ready entry atStore wframe wsp wwidth
  · simpa [storeLinked,portBefore] using native


def secondTrace (s : Cpu) (child : List Discv5.EntrySet.X86_64.Event) : List Event :=
  [44,45,46,47,48].map (marked s.rip) ++
    [.caller ⟨sitePC s.rip 49,5,none,some (s.regs.rsp-72#64-8#64,8)⟩] ++ child.map Event.entrySet

theorem udp_call_exact {g : Grants} {initial before after stored : Cpu} {v6 : Bool}
    (entry : Entry g initial) (ip : IPDone initial before after v6)
    (ready : Discv5.EntrySet.X86_64.Entry g (firstLinked initial before v6))
    (firstPtr : (firstLinked initial before v6).regs.rdi = initial.regs.rdi)
    (port : StoredPort initial before after stored v6) :
    ∃ (t : Cpu) (child : List Discv5.EntrySet.X86_64.Event),
      Replay g initial.rip (continuation initial) stored (secondTrace initial child) t ∧
      UDPDone initial stored t v6 ∧ Discv5.EntrySet.X86_64.Completed (secondLinked initial stored) t child := by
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
  refine ⟨t,child,?_,⟨atNext,frame,restored.trans port.sp,r15.trans port.status,status,?_,?_,result,old,⟨child,native⟩⟩,native⟩
  · simpa [secondTrace,port.sp,List.append_assoc] using path
  · intro j fit
    exact (preserved.1 j fit).trans (port.saved j fit)
  · exact preserved.2.trans port.returnWord

theorem udp_finish_exact {g : Grants} {initial stored after : Cpu} {v6 : Bool}
    (entry : Entry g initial) (done : UDPDone initial stored after v6) :
    ∃ t, Replay g initial.rip (continuation initial) after
      ([marked initial.rip 50,marked initial.rip 51] ++ finishTrace initial) t ∧
      t.rip = continuation initial ∧ t.ms = none := by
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
  refine ⟨t,?_,pc,live⟩
  simpa [List.append_assoc] using path


theorem port_before_sp {initial before after : Cpu} {v6 : Bool}
    (start : StartIP initial before v6) (ip : IPDone initial before after v6) :
    (portBefore initial after v6).regs.rsp = initial.regs.rsp-72#64 := by
  cases v6 <;> simp [portBefore,widthSelected,widthCompared,portTested,portLoaded,ip4PortSetup,ip6PortSetup,
    recordResult,movePC,Cpu.setRip,Regs.set,ip.sp,start.sp]

theorem port_before_width (initial after : Cpu) (v6 : Bool) :
    (portBefore initial after v6).regs.r14 = portWidth (port initial) := by
  cases v6 <;> simp [portBefore,widthSelected,widthCompared,portTested,portLoaded,
    movePC,Cpu.setRip,Regs.set]

theorem store_child_public {s u a b x y : Cpu} {v6 : Bool}
    (same : SamePublic s u) (as : StartIP s a v6) (bs : StartIP u b v6)
    (ax : IPDone s a x v6) (by' : IPDone u b y v6) :
    Discv5.StoreBE.X86_64.SamePublic (storeLinked s x v6) (storeLinked u y v6) := by
  have spS := port_before_sp as ax
  have spU := port_before_sp bs by'
  have widthS := port_before_width s x v6
  have widthU := port_before_width u y v6
  refine ⟨?_,?_,?_,?_⟩
  · simp [Discv5.StoreBE.X86_64.output,storeLinked,linked,storeSetup,movePC,Regs.set,spS,spU,same.inputs.sp]
  · simp [Discv5.StoreBE.X86_64.output,storeLinked,linked,storeSetup,movePC,Regs.set,widthS,widthU,same.port]
  · simp [storeLinked,linked,storeSetup,movePC,Regs.set,spS,spU,same.inputs.sp]
  · simp [storeLinked,linked_return,same.inputs.pc]

theorem store_exact {g : Grants} {initial before after : Cpu} (entry : Entry g initial) (v6 : Bool)
    (start : StartIP initial before v6) (cursor : Cursor initial.rip (if v6 then 31 else 19) after)
    (ip : IPDone initial before after v6) (nonzero : port initial ≠ 0#64) :
    ∃ (t : Cpu) (child : List Discv5.StoreBE.X86_64.Observation),
      Replay g initial.rip (continuation initial) after (storeTrace initial v6 child) t ∧
      StoredPort initial before after t v6 ∧
      Discv5.StoreBE.X86_64.Entry (storeBETarget initial.rip) (storeLinked initial after v6) ∧
      Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip) (storeLinked initial after v6) t child := by
  cases v6
  · exact ip4_store_exact entry cursor ip start.sp start.state start.endpoint start.direction start.accumulator start.saved start.returnWord nonzero
  · exact ip6_store_exact entry cursor ip start.sp start.state start.endpoint start.direction start.accumulator start.saved start.returnWord nonzero

theorem storeTrace_public {s u : Cpu} (same : IPPublic s u) (v6 : Bool)
    (child : List Discv5.StoreBE.X86_64.Observation) : storeTrace s v6 child = storeTrace u v6 child := by
  cases v6 <;> simp [storeTrace,endpointRegion,same.pc,same.sp,same.endpointPointer]

theorem secondTrace_public {s u : Cpu} (same : IPPublic s u)
    (child : List Discv5.EntrySet.X86_64.Event) : secondTrace s child = secondTrace u child := by
  simp [secondTrace,same.pc,same.sp]


theorem finishTrace_public {s u : Cpu} (same : IPPublic s u) : finishTrace s = finishTrace u := by
  simp [finishTrace,restoreTrace,restoreEvent,restoreAddress,same.pc,same.sp]

theorem positive_public_trace {g h : Grants} {s u t v : Cpu} {left right : List Event}
    (es : Entry g s) (eu : Entry h u) (same : SamePublic s u) (v6 : Bool)
    (sf : family s = if v6 then 6#64 else 4#64) (uf : family u = if v6 then 6#64 else 4#64)
    (snz : port s ≠ 0#64) (unz : port u ≠ 0#64)
    (one : Completed g s t left) (two : Completed h u v right) : left = right := by
  obtain ⟨a,startS,as⟩ := start_exact es v6 sf
  obtain ⟨b,startU,bs⟩ := start_exact eu v6 uf
  obtain ⟨x,firstS,callS,cursorS,ax,nativeS⟩ := first_exact es v6 as
  obtain ⟨y,firstU,callU,cursorU,by',nativeU⟩ := first_exact eu v6 bs
  have firstEq := first_child_trace es eu same.inputs as bs ax by' nativeS nativeU
  subst firstU
  have readyS : Discv5.EntrySet.X86_64.Entry g (firstLinked s a v6) := by
    cases v6
    · exact ip4_first_child_ready es as.cursor as.frame as.sp as.state as.endpoint as.direction
    · exact ip6_first_child_ready es as.cursor as.frame as.sp as.state as.endpoint as.direction
  have readyU : Discv5.EntrySet.X86_64.Entry h (firstLinked u b v6) := by
    cases v6
    · exact ip4_first_child_ready eu bs.cursor bs.frame bs.sp bs.state bs.endpoint bs.direction
    · exact ip6_first_child_ready eu bs.cursor bs.frame bs.sp bs.state bs.endpoint bs.direction
  have ptrS : (firstLinked s a v6).regs.rdi = s.regs.rdi := by
    cases v6 <;> simp [firstLinked,linked,ip4Setup,ip6Setup,movePC,Regs.set,as.state]
  have ptrU : (firstLinked u b v6).regs.rdi = u.regs.rdi := by
    cases v6 <;> simp [firstLinked,linked,ip4Setup,ip6Setup,movePC,Regs.set,bs.state]
  obtain ⟨p,storeS,encS,ps,storeReadyS,storeNativeS⟩ := store_exact es v6 as cursorS ax snz
  obtain ⟨q,storeU,encU,pu,storeReadyU,storeNativeU⟩ := store_exact eu v6 bs cursorU by' unz
  have target : storeBETarget s.rip = storeBETarget u.rip := congrArg storeBETarget same.inputs.pc
  have storeEq : storeS = storeU :=
    (_root_.X86_64.discv5_store_be.equal.publicTrace _ _ _ _ _ _ _ storeReadyS
      (target.symm ▸ storeReadyU) (store_child_public same as bs ax by') storeNativeS
      (target.symm ▸ storeNativeU)).1
  subst storeU
  obtain ⟨z,secondS,udpS,zs,nativeSecondS⟩ := udp_call_exact es ax readyS ptrS ps
  obtain ⟨w,secondU,udpU,zu,nativeSecondU⟩ := udp_call_exact eu by' readyU ptrU pu
  have secondEq := second_child_trace es eu same as bs ax by' ps pu zs zu readyS readyU ptrS ptrU nativeSecondS nativeSecondU
  subst secondU
  obtain ⟨lastS,tailS,pcS,liveS⟩ := udp_finish_exact es zs
  obtain ⟨lastU,tailU,pcU,liveU⟩ := udp_finish_exact eu zu
  have doneS : Completed g s lastS (startTrace s v6 ++ (firstTrace s a v6 firstS ++
      (storeTrace s v6 storeS ++ (secondTrace s secondS ++ ([marked s.rip 50,marked s.rip 51] ++ finishTrace s))))) :=
    ⟨startS.append (callS.append (encS.append (udpS.append tailS))),pcS,liveS⟩
  have doneU : Completed h u lastU (startTrace u v6 ++ (firstTrace u b v6 firstS ++
      (storeTrace u v6 storeS ++ (secondTrace u secondS ++ ([marked u.rip 50,marked u.rip 51] ++ finishTrace u))))) :=
    ⟨startU.append (callU.append (encU.append (udpU.append tailU))),pcU,liveU⟩
  have eqS := (completed_unique es one doneS).2
  have eqU := (completed_unique eu two doneU).2
  rw [eqS,eqU,startTrace_public same.inputs,firstTrace_public same.inputs v6 as bs,
    storeTrace_public same.inputs,secondTrace_public same.inputs,finishTrace_public same.inputs,same.inputs.pc]


def unknownTrace (s : Cpu) : List Event :=
  prologueEvents s ++ ([.caller ⟨sitePC s.rip 10,4,some ((endpointRegion s).base+8#64,8),none⟩,
    marked s.rip 11] ++ ([marked s.rip 12] ++ ([marked s.rip 23] ++
    ([marked s.rip 24] ++ (marked s.rip 51 :: finishTrace s)))))

theorem unknown_exact {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (not4 : family initial ≠ 4#64) (not6 : family initial ≠ 6#64) :
    ∃ t, Completed g initial t (unknownTrace initial) := by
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
  refine ⟨t,?_,pc,live⟩
  simpa [unknownTrace] using path

theorem unknown_public_trace {g h : Grants} {s u t v : Cpu} {left right : List Event}
    (es : Entry g s) (eu : Entry h u) (same : SamePublic s u)
    (s4 : family s ≠ 4#64) (s6 : family s ≠ 6#64)
    (u4 : family u ≠ 4#64) (u6 : family u ≠ 6#64)
    (one : Completed g s t left) (two : Completed h u v right) : left = right := by
  obtain ⟨a,doneS⟩ := unknown_exact es s4 s6
  obtain ⟨b,doneU⟩ := unknown_exact eu u4 u6
  rw [(completed_unique es one doneS).2,(completed_unique eu two doneU).2]
  simp [unknownTrace,prologueEvents,saveTrace,saveAddress,finishTrace,restoreTrace,
    restoreEvent,restoreAddress,endpointRegion,same.inputs.pc,same.inputs.sp,same.inputs.endpointPointer]

theorem same_public_trace {g h : Grants} {s u t v : Cpu} {left right : List Event}
    (es : Entry g s) (eu : Entry h u) (same : SamePublic s u)
    (one : Completed g s t left) (two : Completed h u v right) : left = right := by
  by_cases f4 : family s = 4#64
  · have u4 : family u = 4#64 := same.family.symm.trans f4
    by_cases z : port s = 0#64
    · exact zero_public_trace es eu same false f4 u4 z (same.port.symm.trans z) one two
    · exact positive_public_trace es eu same false f4 u4 z (by simpa [← same.port] using z) one two
  · by_cases f6 : family s = 6#64
    · have u6 : family u = 6#64 := same.family.symm.trans f6
      by_cases z : port s = 0#64
      · exact zero_public_trace es eu same true f6 u6 z (same.port.symm.trans z) one two
      · exact positive_public_trace es eu same true f6 u6 z (by simpa [← same.port] using z) one two
    · exact unknown_public_trace es eu same f4 f6 (by simpa [← same.family] using f4)
        (by simpa [← same.family] using f6) one two

end Discv5.SetEndpoint.X86_64
