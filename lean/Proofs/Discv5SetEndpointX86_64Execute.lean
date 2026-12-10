import Proofs.Discv5SetEndpointX86_64Start

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem known_execution {g : Grants} {initial : Cpu} (entry : Entry g initial) (v6 : Bool)
    (known : family initial = if v6 then 6#64 else 4#64) :
    ∃ t events, Completed g initial t events ∧ events.length ≤ 13200 ∧ t.regs.rsp = initial.regs.rsp+8#64 ∧ keptABI initial t ∧
      t.regs.rax = (if port initial = 0#64 then
        Discv5.EntrySet.X86_64.returnCode (afterAddress initial v6).1
      else Discv5.EntrySet.X86_64.returnCode (afterAddress initial v6).1 |||
        Discv5.EntrySet.X86_64.returnCode (afterEndpoint initial v6).1) := by
  have beginPath : ∃ s events, Replay g initial.rip (continuation initial) initial events s ∧ events.length ≤ 20 ∧ StartIP initial s v6 := by
    cases v6
    · exact start_ip4 entry known
    · exact start_ip6 entry known
  obtain ⟨before,_,beginRun,beginBound,start⟩ := beginPath
  have firstPath : ∃ after events, Replay g initial.rip (continuation initial) before events after ∧
      events.length ≤ 6506 ∧ Cursor initial.rip (if v6 then 31 else 19) after ∧ IPDone initial before after v6 := by
    cases v6
    · exact ip4_call_frame entry start.cursor start.frame start.sp start.state start.endpoint start.direction
    · exact ip6_call_frame entry start.cursor start.frame start.sp start.state start.endpoint start.direction
  obtain ⟨after,firstEvents,firstRun,firstBound,firstCursor,ip⟩ := firstPath
  have ready : Discv5.EntrySet.X86_64.Entry g (firstLinked initial before v6) := by
    cases v6
    · exact ip4_first_child_ready entry start.cursor start.frame start.sp start.state start.endpoint start.direction
    · exact ip6_first_child_ready entry start.cursor start.frame start.sp start.state start.endpoint start.direction
  have firstPtr : (firstLinked initial before v6).regs.rdi = initial.regs.rdi := by
    cases v6 <;> simp [firstLinked,linked,ip4Setup,ip6Setup,movePC,Regs.set,start.state]
  by_cases zero : port initial = 0#64
  · have suffix : ∃ t events, Replay g initial.rip (continuation initial) after events t ∧ events.length ≤ 30 ∧
        t.rip = continuation initial ∧ t.ms = none ∧ t.regs.rsp = initial.regs.rsp+8#64 ∧
        keptABI initial t ∧ t.mem = after.mem ∧
        t.regs.rax = Discv5.EntrySet.X86_64.returnCode (afterAddress initial v6).1 := by
      cases v6
      · exact ip4_zero_finish entry firstCursor ip start.sp start.endpoint start.accumulator start.saved start.returnWord zero
      · exact ip6_zero_finish entry firstCursor ip start.sp start.endpoint start.accumulator start.saved start.returnWord zero
    obtain ⟨t,tail,run,tailBound,pc,live,sp,abi,mem,status⟩ := suffix
    have path := beginRun.append (firstRun.append run)
    refine ⟨t,_,⟨path,pc,live⟩,?_,sp,abi,?_⟩
    · simp only [List.length_append]; omega
    · simpa [zero] using status
  · have encoder : ∃ stored events, Replay g initial.rip (continuation initial) after events stored ∧ events.length ≤ 100 ∧
        StoredPort initial before after stored v6 := by
      cases v6
      · exact ip4_store_port entry firstCursor ip start.sp start.state start.endpoint start.direction
          start.accumulator start.saved start.returnWord zero
      · exact ip6_store_port entry firstCursor ip start.sp start.state start.endpoint start.direction
          start.accumulator start.saved start.returnWord zero
    obtain ⟨stored,storeEvents,storeRun,storeBound,port⟩ := encoder
    obtain ⟨updated,udpEvents,udpRun,udpBound,udp⟩ := udp_call entry ip ready firstPtr port
    obtain ⟨t,tail,finish,tailBound,pc,live,sp,abi,mem,status⟩ := udp_finish entry udp
    have path := beginRun.append (firstRun.append (storeRun.append (udpRun.append finish)))
    refine ⟨t,_,⟨path,pc,live⟩,?_,sp,abi,?_⟩
    · simp only [List.length_append]; omega
    · simpa [zero] using status

end Discv5.SetEndpoint.X86_64
