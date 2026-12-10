import Proofs.Discv5SetEndpointX86_64ZeroPort

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

structure StoredPort (initial before after stored : Cpu) (v6 : Bool) : Prop where
  cursor : Cursor initial.rip 44 stored
  frame : PostFrame initial stored.mem
  sp : stored.regs.rsp = initial.regs.rsp-72#64
  state : stored.regs.rbx = initial.regs.rdi
  direction : stored.flags.df = false
  key : stored.regs.r12 = (literalRegion initial.rip (if v6 then expectedUDP6 else expectedUDP)).base
  keyLen : stored.regs.r13.toNat = (if v6 then expectedUDP6 else expectedUDP).2.length
  width : stored.regs.r14.toNat ≤ 8
  input : Discv5.EntrySet.X86_64.input (linked (secondSetup initial stored) initial.rip 49
    (entrySetTarget initial.rip)) = portRow initial v6
  status : stored.regs.r15 = Discv5.EntrySet.X86_64.returnCode (afterAddress initial v6).1
  saved : ∀ j < 6, stored.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!
  returnWord : stored.mem.readSize .q initial.regs.rsp = continuation initial
  table : ∀ a, (table initial).Contains a → stored.mem.read a = after.mem.read a

theorem ip4_store_port {g : Grants} {initial before after : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 19 after) (ip : IPDone initial before after false)
    (sp : before.regs.rsp = initial.regs.rsp-72#64) (state : before.regs.rbx = initial.regs.rdi)
    (endpoint : before.regs.rbp = initial.regs.rsi) (direction : before.flags.df = false)
    (acc : before.regs.r15 = 0#64)
    (words : ∀ j < 6, before.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!)
    (ret : before.mem.readSize .q initial.regs.rsp = continuation initial) (nonzero : port initial ≠ 0#64) :
    ∃ t events, Replay g initial.rip (continuation initial) after events t ∧ events.length ≤ 100 ∧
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
  refine ⟨t,_,path,?_,⟨tc,tframe,tsp,regs.1.trans wstate,regs.2.2.2.2.2.2.trans wdir,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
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

theorem ip6_store_port {g : Grants} {initial before after : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 31 after) (ip : IPDone initial before after true)
    (sp : before.regs.rsp = initial.regs.rsp-72#64) (state : before.regs.rbx = initial.regs.rdi)
    (endpoint : before.regs.rbp = initial.regs.rsi) (direction : before.flags.df = false)
    (acc : before.regs.r15 = 0#64)
    (words : ∀ j < 6, before.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!)
    (ret : before.mem.readSize .q initial.regs.rsp = continuation initial) (nonzero : port initial ≠ 0#64) :
    ∃ t events, Replay g initial.rip (continuation initial) after events t ∧ events.length ≤ 100 ∧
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
  refine ⟨t,_,path,?_,⟨tc,tframe,tsp,regs.1.trans wstate,regs.2.2.2.2.2.2.trans wdir,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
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

end Discv5.SetEndpoint.X86_64
