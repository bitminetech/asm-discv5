import Proofs.Discv5SetEndpointX86_64IPCall

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem ip4_zero_finish {g : Grants} {initial before after : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 19 after) (ip : IPDone initial before after false)
    (sp : before.regs.rsp = initial.regs.rsp-72#64)
    (endpoint : before.regs.rbp = initial.regs.rsi) (acc : before.regs.r15 = 0#64)
    (words : ∀ j < 6, before.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!)
    (ret : before.mem.readSize .q initial.regs.rsp = continuation initial) (zero : port initial = 0#64) :
    ∃ t events, Replay g initial.rip (continuation initial) after events t ∧ events.length ≤ 30 ∧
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
  refine ⟨t,_,path,?_,pc,live,rsp,abi,?_,rax.trans status⟩
  · simp [finishTrace,restoreTrace]
  · simpa [q,p,portTested,portLoaded,a,ip4PortSetup,recordResult,movePC,Cpu.setRip] using mem

theorem ip6_zero_finish {g : Grants} {initial before after : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 31 after) (ip : IPDone initial before after true)
    (sp : before.regs.rsp = initial.regs.rsp-72#64)
    (endpoint : before.regs.rbp = initial.regs.rsi) (acc : before.regs.r15 = 0#64)
    (words : ∀ j < 6, before.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!)
    (ret : before.mem.readSize .q initial.regs.rsp = continuation initial) (zero : port initial = 0#64) :
    ∃ t events, Replay g initial.rip (continuation initial) after events t ∧ events.length ≤ 30 ∧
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
  refine ⟨t,_,path,?_,pc,live,rsp,abi,?_,rax.trans status⟩
  · simp [finishTrace,restoreTrace]
  · simpa [q,p,portTested,portLoaded,a,ip6PortSetup,recordResult,movePC,Cpu.setRip] using mem

end Discv5.SetEndpoint.X86_64
