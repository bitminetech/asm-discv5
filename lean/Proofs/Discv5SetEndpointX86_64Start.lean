import Proofs.Discv5SetEndpointX86_64UDPCall

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

structure StartIP (initial s : Cpu) (v6 : Bool) : Prop where
  cursor : Cursor initial.rip (if v6 then 25 else 13) s
  frame : StackFrame initial s.mem
  sp : s.regs.rsp = initial.regs.rsp-72#64
  state : s.regs.rbx = initial.regs.rdi
  endpoint : s.regs.rbp = initial.regs.rsi
  direction : s.flags.df = false
  accumulator : s.regs.r15 = 0#64
  saved : ∀ j < 6, s.mem.readN (saveAddress initial j) 8 = initial.regs.get saves[j]!
  returnWord : s.mem.readSize .q initial.regs.rsp = continuation initial

theorem start_ip4 {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (family4 : family initial = 4#64) :
    ∃ s events, Replay g initial.rip (continuation initial) initial events s ∧ events.length ≤ 20 ∧ StartIP initial s false := by
  obtain ⟨u,pro,cu,bx,bp,sp,acc,frame,words,df⟩ := prologue entry
  have endpoint : u.regs.rbp = (endpointRegion initial).base := by simpa [endpointRegion] using bp
  obtain ⟨dispatch,atBranch⟩ := family_dispatch entry cu endpoint frame
  have branch := family_branch_four entry atBranch family4
  let s := (familyCompared initial u).setRip (sitePC initial.rip 13)
  have sc : Cursor initial.rip 13 s := ⟨atBranch.loaded,atBranch.live,rfl⟩
  have sf : StackFrame initial s.mem := by simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip] using frame
  have path := pro.append (dispatch.append branch)
  refine ⟨s,_,path,?_,⟨sc,sf,?_,?_,?_,?_,?_,?_,sf.returnWord entry⟩⟩
  · simp [prologueEvents,saveTrace]
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using sp
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using bx
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using bp
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set,Flags.sub,Flags.fromResult,df] using entry.directionClear
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using acc
  · simpa [s,familyCompared,familyLoaded,movePC,Cpu.setRip] using words

theorem start_ip6 {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (family6 : family initial = 6#64) :
    ∃ s events, Replay g initial.rip (continuation initial) initial events s ∧ events.length ≤ 20 ∧ StartIP initial s true := by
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
  · simp [prologueEvents,saveTrace]
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using sp
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using bx
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using bp
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set,Flags.sub,Flags.fromResult,df] using entry.directionClear
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip,Regs.set] using acc
  · simpa [s,family6Compared,v,familyCompared,familyLoaded,movePC,Cpu.setRip] using words

theorem unknown_execution {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (not4 : family initial ≠ 4#64) (not6 : family initial ≠ 6#64) :
    ∃ t events, Completed g initial t events ∧ events.length ≤ 40 ∧ t.regs.rax = 0#64 ∧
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
  refine ⟨t,_,⟨path,pc,live⟩,?_,rax.trans zero,rsp,abi,?_⟩
  · simp [prologueEvents,saveTrace,finishTrace,restoreTrace]
  · rwa [mem]

end Discv5.SetEndpoint.X86_64
