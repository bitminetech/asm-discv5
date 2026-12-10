import Proofs.Discv5SetEndpointX86_64Extras

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem first_view {g : Grants} {initial before after : Cpu} {v6 : Bool}
    (ip : IPDone initial before after v6)
    (ready : Discv5.EntrySet.X86_64.Entry g (firstLinked initial before v6))
    (ptr : (firstLinked initial before v6).regs.rdi = initial.regs.rdi) :
    after.mem.readSize .q (Discv5.EntrySet.X86_64.countAddress initial) =
      BitVec.ofNat 64 (afterAddress initial v6).2.length ∧
    Discv5.EntrySet.X86_64.entries initial after.mem (afterAddress initial v6).2.length =
      (afterAddress initial v6).2 := by
  have view := entry_update_view ready ip.result
  have rows : (Discv5.EntrySet.update (Discv5.EntrySet.X86_64.oldEntries (firstLinked initial before v6))
      (Discv5.EntrySet.X86_64.input (firstLinked initial before v6))).2 = (afterAddress initial v6).2 := by
    simp [firstLinked,ip.old,ip.input,afterAddress]
  rw [rows] at view
  constructor
  · simpa [Discv5.EntrySet.X86_64.countAddress,Discv5.EntrySet.X86_64.stateAddress,ptr] using view.1
  · have eq : Discv5.EntrySet.X86_64.entries (firstLinked initial before v6) after.mem (afterAddress initial v6).2.length =
        Discv5.EntrySet.X86_64.entries initial after.mem (afterAddress initial v6).2.length := by
      simp [Discv5.EntrySet.X86_64.entries,Discv5.EntrySet.X86_64.readSlot,
        Discv5.EntrySet.X86_64.slotByte,Discv5.EntrySet.X86_64.slotAddress,
        Discv5.EntrySet.X86_64.entriesAddress,Discv5.EntrySet.X86_64.stateAddress,ptr]
    exact eq.symm.trans view.2.1


theorem second_view {g : Grants} {initial before after stored updated : Cpu} {v6 : Bool}
    (entry : Entry g initial) (ip : IPDone initial before after v6)
    (ready : Discv5.EntrySet.X86_64.Entry g (firstLinked initial before v6))
    (firstPtr : (firstLinked initial before v6).regs.rdi = initial.regs.rdi)
    (port : StoredPort initial before after stored v6) (udp : UDPDone initial stored updated v6) :
    updated.mem.readSize .q (Discv5.EntrySet.X86_64.countAddress initial) =
      BitVec.ofNat 64 (afterEndpoint initial v6).2.length ∧
    Discv5.EntrySet.X86_64.entries initial updated.mem (afterEndpoint initial v6).2.length =
      (afterEndpoint initial v6).2 := by
  let datum := if v6 then expectedUDP6 else expectedUDP
  have member : datum ∈ literalBindings := by cases v6 <;> decide
  have bounds : 0 < datum.2.length ∧ datum.2.length ≤ Discv5.EntrySet.keyCapacity := by cases v6 <;> decide
  have same : ∀ a, (table initial).Contains a → (secondLinked initial stored).mem.read a = after.mem.read a := by
    intro a hit
    exact (second_linked_table_same entry port.sp a hit).trans (port.table a hit)
  have nextReady := second_ready_after_first entry port.cursor port.frame port.sp port.state port.direction
    member port.key port.keyLen bounds port.width ready ip.result firstPtr same
  have view := entry_update_view nextReady udp.result
  have rows : (Discv5.EntrySet.update (Discv5.EntrySet.X86_64.oldEntries (secondLinked initial stored))
      (Discv5.EntrySet.X86_64.input (secondLinked initial stored))).2 = (afterEndpoint initial v6).2 := by
    have input : Discv5.EntrySet.X86_64.input (secondLinked initial stored) = portRow initial v6 := port.input
    rw [udp.old,input]
    rfl
  change (let rows := (Discv5.EntrySet.update (Discv5.EntrySet.X86_64.oldEntries (secondLinked initial stored))
      (Discv5.EntrySet.X86_64.input (secondLinked initial stored))).2
    updated.mem.readSize .q (Discv5.EntrySet.X86_64.countAddress (secondLinked initial stored)) = BitVec.ofNat 64 rows.length ∧
      Discv5.EntrySet.X86_64.entries (secondLinked initial stored) updated.mem rows.length = rows ∧
      rows.length ≤ Discv5.EntrySet.capacity ∧ rows.Pairwise Discv5.SetEndpoint.KeyBefore ∧ ∀ row ∈ rows, row.Valid) at view
  rw [rows] at view
  have ptr : (secondLinked initial stored).regs.rdi = initial.regs.rdi := by
    simp [secondLinked,linked,secondSetup,movePC,Regs.set,port.state]
  constructor
  · simpa [Discv5.EntrySet.X86_64.countAddress,Discv5.EntrySet.X86_64.stateAddress,ptr] using view.1
  · have eq : Discv5.EntrySet.X86_64.entries (secondLinked initial stored) updated.mem (afterEndpoint initial v6).2.length =
        Discv5.EntrySet.X86_64.entries initial updated.mem (afterEndpoint initial v6).2.length := by
      simp [Discv5.EntrySet.X86_64.entries,Discv5.EntrySet.X86_64.readSlot,
        Discv5.EntrySet.X86_64.slotByte,Discv5.EntrySet.X86_64.slotAddress,
        Discv5.EntrySet.X86_64.entriesAddress,Discv5.EntrySet.X86_64.stateAddress,ptr]
    exact eq.symm.trans view.2.1


theorem one_entry_update {s : Cpu} (v6 : Bool) (known : family s = if v6 then 6#64 else 4#64)
    (zero : port s = 0#64) :
    update (Discv5.EntrySet.X86_64.oldEntries s) (requestedEntries s) =
      (decide ((afterAddress s v6).1 = .full),(afterAddress s v6).2) := by
  have writes : requestedEntries s = [addressRow s v6] := by
    cases v6
    · simpa [zero] using requested_ipv4 s known
    · simpa [zero] using requested_ipv6 s known
  rw [writes]
  rfl

theorem two_entry_update {s : Cpu} (v6 : Bool) (known : family s = if v6 then 6#64 else 4#64)
    (nonzero : port s ≠ 0#64) :
    update (Discv5.EntrySet.X86_64.oldEntries s) (requestedEntries s) =
      (decide ((afterAddress s v6).1 = .full) || decide ((afterEndpoint s v6).1 = .full),
        (afterEndpoint s v6).2) := by
  have writes : requestedEntries s = [addressRow s v6,portRow s v6] := by
    cases v6
    · simpa [nonzero] using requested_ipv4 s known
    · simpa [nonzero] using requested_ipv6 s known
  rw [writes]
  rfl

theorem result_code (outcome : Discv5.EntrySet.Outcome) :
    Discv5.EntrySet.X86_64.returnCode outcome = (if decide (outcome = .full) then 1#64 else 0#64) := by
  cases outcome <;> rfl

theorem status_or (a b : Bool) :
    (if a then 1#64 else 0#64) ||| (if b then 1#64 else 0#64) = (if a || b then 1#64 else 0#64) := by
  cases a <;> cases b <;> decide


theorem known_result_execution {g : Grants} {initial : Cpu} (entry : Entry g initial) (v6 : Bool)
    (known : family initial = if v6 then 6#64 else 4#64) :
    ∃ t events, Completed g initial t events ∧ Result initial t := by
  have beginPath : ∃ s events, Replay g initial.rip (continuation initial) initial events s ∧ AllGranted g initial events ∧ StartIP initial s v6 := by
    cases v6
    · exact start_ip4_granted entry known
    · exact start_ip6_granted entry known
  obtain ⟨before,_,beginRun,_,start⟩ := beginPath
  have firstPath : ∃ after events, Replay g initial.rip (continuation initial) before events after ∧
      AllGranted g initial events ∧ events.length ≤ 6506 ∧ Cursor initial.rip (if v6 then 31 else 19) after ∧ IPDone initial before after v6 := by
    cases v6
    · exact ip4_call_frame_granted entry start.cursor start.frame start.sp start.state start.endpoint start.direction
    · exact ip6_call_frame_granted entry start.cursor start.frame start.sp start.state start.endpoint start.direction
  obtain ⟨after,_,firstRun,_,_,firstCursor,ip⟩ := firstPath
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
    obtain ⟨t,tail,run,_,pc,live,_,_,mem,status⟩ := suffix
    have path := beginRun.append (firstRun.append run)
    refine ⟨t,_,⟨path,pc,live⟩,?_⟩
    have view := first_view ip ready firstPtr
    unfold Result
    rw [one_entry_update v6 known zero]
    dsimp only
    refine ⟨status.trans (result_code _),?_,?_,?_⟩
    · exact (congrArg (fun m => m.readSize .q (Discv5.EntrySet.X86_64.countAddress initial)) mem).trans view.1
    · exact (congrArg (fun m => Discv5.EntrySet.X86_64.entries initial m (afterAddress initial v6).2.length) mem).trans view.2
    · exact mem.symm ▸ ip.frame
  · have encoder : ∃ stored events, Replay g initial.rip (continuation initial) after events stored ∧ events.length ≤ 100 ∧
        StoredPort initial before after stored v6 := by
      cases v6
      · exact ip4_store_port entry firstCursor ip start.sp start.state start.endpoint start.direction
          start.accumulator start.saved start.returnWord zero
      · exact ip6_store_port entry firstCursor ip start.sp start.state start.endpoint start.direction
          start.accumulator start.saved start.returnWord zero
    obtain ⟨stored,_,storeRun,_,port⟩ := encoder
    obtain ⟨updated,_,udpRun,_,udp⟩ := udp_call entry ip ready firstPtr port
    obtain ⟨t,_,finish,_,pc,live,_,_,mem,status⟩ := udp_finish entry udp
    have path := beginRun.append (firstRun.append (storeRun.append (udpRun.append finish)))
    refine ⟨t,_,⟨path,pc,live⟩,?_⟩
    have view := second_view entry ip ready firstPtr port udp
    unfold Result
    rw [two_entry_update v6 known zero]
    dsimp only
    refine ⟨?_,?_,?_,?_⟩
    · rw [result_code, result_code, status_or] at status
      exact status
    · exact (congrArg (fun m => m.readSize .q (Discv5.EntrySet.X86_64.countAddress initial)) mem).trans view.1
    · exact (congrArg (fun m => Discv5.EntrySet.X86_64.entries initial m (afterEndpoint initial v6).2.length) mem).trans view.2
    · exact mem.symm ▸ udp.frame


theorem unknown_result_execution {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (four : family initial ≠ 4#64) (six : family initial ≠ 6#64) :
    ∃ t events, Completed g initial t events ∧ Result initial t := by
  obtain ⟨t,events,done,_,status,_,_,frame⟩ := unknown_execution entry four six
  refine ⟨t,events,done,?_⟩
  have writes : requestedEntries initial = [] := by simp [requestedEntries,four,six]
  unfold Result
  rw [writes]
  change t.regs.rax = 0#64 ∧
    t.mem.readSize .q (Discv5.EntrySet.X86_64.countAddress initial) =
      BitVec.ofNat 64 (Discv5.EntrySet.X86_64.oldEntries initial).length ∧
    Discv5.EntrySet.X86_64.entries initial t.mem (Discv5.EntrySet.X86_64.oldEntries initial).length =
      Discv5.EntrySet.X86_64.oldEntries initial ∧ PostFrame initial t.mem
  have length : (Discv5.EntrySet.X86_64.oldEntries initial).length = Discv5.EntrySet.X86_64.count initial := by
    simp [Discv5.EntrySet.X86_64.oldEntries,Discv5.EntrySet.X86_64.entries]
  rw [length]
  refine ⟨status,?_,?_,?_⟩
  · simpa [Discv5.EntrySet.X86_64.count] using frame.countWord entry
  · exact frame.entries entry (by omega)
  · intro a noStack _
    exact frame a noStack

theorem completed_result {g : Grants} {initial final : Cpu} {events : List Event}
    (entry : Entry g initial) (done : Completed g initial final events) : Result initial final := by
  have existsRun : ∃ t trace, Completed g initial t trace ∧ Result initial t := by
    by_cases four : family initial = 4#64
    · exact known_result_execution entry false four
    · by_cases six : family initial = 6#64
      · exact known_result_execution entry true six
      · exact unknown_result_execution entry four six
  obtain ⟨other,trace,run,result⟩ := existsRun
  have eq := (completed_unique entry run done).1
  exact eq ▸ result

end Discv5.SetEndpoint.X86_64
