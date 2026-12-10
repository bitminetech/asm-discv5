import Proofs.Discv5SetEndpointX86_64TableFrame

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline Discv5.EntrySet
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

/-- A linked first IP call inherits the native entry-set preconditions from the caller. -/
theorem first_child_ready {g : Grants} {s u : Cpu} (entry : Entry g s)
    (frame : StackFrame s u.mem) (live : u.ms = none)
    (pc : u.rip = entrySetTarget s.rip) (sp : u.regs.rsp = s.regs.rsp-80#64)
    (direction : u.flags.df = false) (pointer : u.regs.rdi = s.regs.rdi)
    {datum : Int × List UInt8} {n : Nat} (member : datum ∈ literalBindings) (fit : n ≤ 16)
    (keyEq : Discv5.EntrySet.X86_64.keyLoan u = literalRegion s.rip datum)
    (valueEq : Discv5.EntrySet.X86_64.valueLoan u = Discv5.EntrySet.X86_64.piece (endpointRegion s) 16 n)
    (keys : 0 < Discv5.EntrySet.X86_64.keyLength u ∧ Discv5.EntrySet.X86_64.keyLength u ≤ keyCapacity)
    (values : Discv5.EntrySet.X86_64.valueLength u ≤ valueCapacity)
    {i : Site} (site : EntryCall i)
    (returns : Discv5.EntrySet.X86_64.continuation u = sitePC s.rip i+5#64) :
    Discv5.EntrySet.X86_64.Entry g u := by
  have tableEq : Discv5.EntrySet.X86_64.table u = table s := by
    simp [Discv5.EntrySet.X86_64.table,Discv5.EntrySet.X86_64.countAddress,
      Discv5.EntrySet.X86_64.stateAddress,Discv5.SetEndpoint.X86_64.table,pointer]
  obtain ⟨callerEq,copyEq⟩ := child_code_regions pc
  have text := child_text_authority entry pc
  have read := child_read_authority entry sp member fit tableEq keyEq valueEq
  have write := child_write_authority entry sp tableEq
  have stackApart := child_stack_separation entry sp member fit tableEq keyEq valueEq callerEq copyEq
  have tableApart := child_table_separation entry sp member fit tableEq keyEq valueEq callerEq copyEq
  have target := child_return_target entry site
  have old := frame.oldEntries entry pointer
  have countEq : Discv5.EntrySet.X86_64.count u = Discv5.EntrySet.X86_64.count s := by
    have h := congrArg BitVec.toNat (frame.countWord entry)
    simpa [Discv5.EntrySet.X86_64.count,Discv5.EntrySet.X86_64.countAddress,
      Discv5.EntrySet.X86_64.stateAddress,pointer] using h
  have spNat : u.regs.rsp.toNat = s.regs.rsp.toNat - 80 := by
    rw [sp,BitVec.toNat_sub_of_le (by change 80 ≤ s.regs.rsp.toNat; have := entry.stackLower; omega)]
    rfl
  refine {
    live := live
    callerImage := ?_
    copyImage := ?_
    below := ?_
    stackLower := ?_
    stackUpper := ?_
    stackAligned := ?_
    directionClear := direction
    stateValid := ?_
    keys := keys
    values := values
    countBound := ?_
    validSlots := ?_
    ordered := ?_
    textValid := ?_
    textSeparate := text.2
    readValid := ?_
    readGranted := ?_
    readCanonical := ?_
    writeGranted := write
    textGranted := ?_
    stackApart := stackApart
    tableApart := tableApart
    returnOutside := ?_
    returnExecutable := ?_
    returnCanonical := ?_ }
  · rw [pc]; exact frame.entryImage entry
  · rw [pc]; exact frame.copyImage entry
  · rw [pc]; unfold entrySetTarget
    rw [BitVec.toNat_sub_of_le (by change 640 ≤ s.rip.toNat; have := entry.below; omega)]
    change 5232 ≤ s.rip.toNat - 640
    have := entry.below; omega
  · rw [spNat]; have := entry.stackLower; omega
  · rw [spNat]; have := entry.stackUpper; omega
  · rw [spNat]; have lo := entry.stackLower; have aligned := entry.stackAligned; omega
  · simpa [Discv5.EntrySet.X86_64.stateAddress,pointer,Discv5.SetEndpoint.X86_64.stateAddress] using entry.stateValid
  · rw [countEq]; exact entry.countBound
  · rw [old]; exact entry.slotsValid
  · rw [old]; exact entry.sorted
  · intro r hr; exact (text.1 r hr).1
  · intro r hr; exact (read r hr).1
  · intro r hr a ha; exact ((read r hr).2 a ha).1
  · intro r hr a ha; exact ((read r hr).2 a ha).2
  · intro r hr; exact (text.1 r hr).2
  · intro r hr
    rw [returns]
    apply target.1 r
    simpa [Discv5.EntrySet.X86_64.codeRegions,callerEq,copyEq] using hr
  · rw [returns]; exact target.2.1
  · rw [returns]; exact target.2.2

theorem ip4_first_child_ready {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 13 s) (frame : StackFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (state : s.regs.rbx = initial.regs.rdi) (endpoint : s.regs.rbp = initial.regs.rsi)
    (direction : s.flags.df = false) :
    Discv5.EntrySet.X86_64.Entry g (linked (ip4Setup initial s) initial.rip 18 (entrySetTarget initial.rip)) := by
  let v := ip4Setup initial s
  let u := linked v initial.rip 18 (entrySetTarget initial.rip)
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (ip4_registers initial s).2.2.2.2.2.trans sp
  have vf : StackFrame initial v.mem := by simpa [v,ip4Setup,movePC] using frame
  have uf : StackFrame initial u.mem := StackFrame.linked entry vf vsp 18 (entrySetTarget initial.rip)
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by
    simp only [u,linked,Regs.set,vsp]
    bv_decide
  have ptr : u.regs.rdi = initial.regs.rdi := by simp [u,linked,v,ip4Setup,movePC,Regs.set,state]
  have regions := ip4_linked_regions initial s state endpoint
  apply first_child_ready entry uf (datum:=expectedIP) (n:=4) (i:=18)
    ?_ rfl usp ?_ ptr (by simp [literalBindings]) (by decide) regions.2.1 regions.2.2 ?_ ?_ (by simp [EntryCall])
  · exact linked_return v initial.rip 18 (entrySetTarget initial.rip)
  · simpa [u,linked,v,ip4Setup,movePC] using cursor.live
  · simpa [u,linked,v,ip4Setup,movePC] using direction
  · simp [u,linked,v,ip4Setup,movePC,Regs.set,Discv5.EntrySet.X86_64.keyLength,keyCapacity]
  · simp [u,linked,v,ip4Setup,movePC,Regs.set,Discv5.EntrySet.X86_64.valueLength,valueCapacity]

theorem ip6_first_child_ready {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 25 s) (frame : StackFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (state : s.regs.rbx = initial.regs.rdi) (endpoint : s.regs.rbp = initial.regs.rsi)
    (direction : s.flags.df = false) :
    Discv5.EntrySet.X86_64.Entry g (linked (ip6Setup initial s) initial.rip 30 (entrySetTarget initial.rip)) := by
  let v := ip6Setup initial s
  let u := linked v initial.rip 30 (entrySetTarget initial.rip)
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (ip6_registers initial s).2.2.2.2.2.trans sp
  have vf : StackFrame initial v.mem := by simpa [v,ip6Setup,movePC] using frame
  have uf : StackFrame initial u.mem := StackFrame.linked entry vf vsp 30 (entrySetTarget initial.rip)
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by
    simp only [u,linked,Regs.set,vsp]
    bv_decide
  have ptr : u.regs.rdi = initial.regs.rdi := by simp [u,linked,v,ip6Setup,movePC,Regs.set,state]
  have regions := ip6_linked_regions initial s state endpoint
  apply first_child_ready entry uf (datum:=expectedIP6) (n:=16) (i:=30)
    ?_ rfl usp ?_ ptr (by simp [literalBindings]) (by decide) regions.2.1 regions.2.2 ?_ ?_ (by simp [EntryCall])
  · exact linked_return v initial.rip 30 (entrySetTarget initial.rip)
  · simpa [u,linked,v,ip6Setup,movePC] using cursor.live
  · simpa [u,linked,v,ip6Setup,movePC] using direction
  · simp [u,linked,v,ip6Setup,movePC,Regs.set,Discv5.EntrySet.X86_64.keyLength,keyCapacity]
  · simp [u,linked,v,ip6Setup,movePC,Regs.set,Discv5.EntrySet.X86_64.valueLength,valueCapacity]

end Discv5.SetEndpoint.X86_64
