import Proofs.Discv5SetEndpointARM64Positive

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline

set_option maxRecDepth 11500
set_option maxHeartbeats 2600000

def KeptABI (s t : State) : Prop :=
  t.sp = s.sp ∧ ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

structure Run (s t : State) (events : List Event) : Prop where
  completed : Completed s t events
  result : Result s t
  abi : KeptABI s t
  bound : events.length ≤ 13200

theorem unknown_run {s : State} (entry : Entry s) (notFour : family s ≠ 4#64) (notSix : family s ≠ 6#64) :
    ∃ t events, Run s t events := by
  obtain ⟨t,done,code,mem,sp,kept⟩ := unknown_family entry notFour notSix
  have writes : requestedEntries s = [] := by simp [requestedEntries,notFour,notSix]
  have frame : StackFrame s t.mem := mem.symm ▸ spilled_frame entry 6 (by decide)
  have initialLength : (Discv5.EntrySet.ARM64.oldEntries s).length = Discv5.EntrySet.ARM64.count s :=
    by simp [Discv5.EntrySet.ARM64.oldEntries,Discv5.EntrySet.ARM64.entries]
  have count : t.mem.read64 (Discv5.EntrySet.ARM64.countAddress s) =
      BitVec.ofNat 64 (Discv5.EntrySet.ARM64.oldEntries s).length := by
    rw [frame.countWord entry,initialLength]
    simp only [Discv5.EntrySet.ARM64.count,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have view : Discv5.EntrySet.ARM64.entries s t.mem (Discv5.EntrySet.ARM64.oldEntries s).length =
      Discv5.EntrySet.ARM64.oldEntries s := by
    rw [initialLength]
    exact table_entries_eq entry entry.countBound entry.slotsValid (fun _ a => frame.tableCells entry a)
  have result : Result s t := by
    unfold Result
    rw [writes]
    exact ⟨code,count,view,Frame.fromStack frame⟩
  refine ⟨t,unknownTrace s,⟨done,result,⟨sp,kept⟩,?_⟩⟩
  simp [unknownTrace,setupEvents,saveEvents,dispatchEvents,finishTrace,restoreTrace,notFour]

theorem positive_run {s : State} (entry : Entry s) (table : Equal Discv5.EntrySet.ARM64.requirements)
    (store : Equal Discv5.StoreBE.ARM64.requirements) (v6 : Bool)
    (known : family s = if v6 then 6#64 else 4#64) (nonzero : port s ≠ 0#64) :
    ∃ t events, Run s t events := by
  obtain ⟨config,ca⟩ := configure entry
  obtain ⟨dispatched,cb⟩ := dispatch entry ca
  obtain ⟨u,firstEvents,first,ip,ipBound,_⟩ := address_call entry table v6 known cb
  obtain ⟨w,beEvents,be,stored,storeBound,_⟩ := store_port entry store v6 ip nonzero
  obtain ⟨x,udpEvents,udp,changed,udpBound,_⟩ := udp_call entry table ip stored nonzero
  obtain ⟨t,tail,pc,live,sp,result,kept,_⟩ := positive_finish entry known nonzero changed
  have path := (prologue entry).append (config.append (dispatched.append (first.append (be.append (udp.append tail)))))
  refine ⟨t,_,⟨⟨path,pc,live⟩,result,⟨sp,kept⟩,?_⟩⟩
  simp only [setupEvents,saveEvents,dispatchEvents,ipPrefixEvents,portSetupEvents,portDecisionEvents,
    finishTrace,restoreTrace,List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range]
  by_cases f : family s = 4#64 <;> cases v6 <;> simp [f] <;> omega

theorem executed {s : State} (entry : Entry s) (table : Equal Discv5.EntrySet.ARM64.requirements)
    (store : Equal Discv5.StoreBE.ARM64.requirements) : ∃ t events, Run s t events := by
  by_cases four : family s = 4#64
  · by_cases zero : port s = 0#64
    · obtain ⟨t,events,done,result,sp,bound,kept⟩ := zero_port_run entry table false four zero
      exact ⟨t,events,⟨done,result,⟨sp,kept⟩,by omega⟩⟩
    · exact positive_run entry table store false four zero
  · by_cases six : family s = 6#64
    · by_cases zero : port s = 0#64
      · obtain ⟨t,events,done,result,sp,bound,kept⟩ := zero_port_run entry table true six zero
        exact ⟨t,events,⟨done,result,⟨sp,kept⟩,by omega⟩⟩
      · exact positive_run entry table store true six zero
    · exact unknown_run entry four six

end Discv5.SetEndpoint.ARM64
