import Proofs.Discv5SetEndpointARM64Port

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (write_same)
open Discv5.EntrySet (Outcome)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem one_entry_update {s : State} (v6 : Bool) (known : family s = if v6 then 6#64 else 4#64)
    (zero : port s = 0#64) :
    update (Discv5.EntrySet.ARM64.oldEntries s) (requestedEntries s) =
      (decide ((afterAddress s v6).1 = .full),(afterAddress s v6).2) := by
  have writes : requestedEntries s = [addressRow s v6] := by
    cases v6
    · change family s=4#64 at known
      unfold requestedEntries
      simp [known, abiIPv4Entries, ipv4_entries, zero, addressRow]
    · change family s=6#64 at known
      have neq : ¬ (6#64) = 4#64 := by decide
      unfold requestedEntries
      simp [known, neq, abiIPv6Entries, ipv6_entries, zero, addressRow]
  rw [writes]
  rfl

theorem result_code (outcome : Outcome) :
    Discv5.EntrySet.ARM64.returnCode outcome = resultCode (decide (outcome = .full)) := by
  cases outcome <;> rfl

theorem zero_port_finish {initial s : State} (entry : Entry initial) (v6 : Bool)
    (known : family initial = if v6 then 6#64 else 4#64)
    (zero : port initial = 0#64) (ip : IPDone initial s v6) :
    ∃ t, Replay initial.pc (continuation initial) s
      (portSetupEvents initial v6 ++ portDecisionEvents initial ++ [marked initial 51] ++ finishTrace initial) t ∧
      t.pc = continuation initial ∧ t.status = .Running ∧ t.sp = initial.sp ∧
      Result initial t ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = initial.readReg64 (.gpr r)) ∧
      t.mem = s.mem := by
  obtain ⟨prefixRun,after⟩ := port_decision entry v6 ip
  rw [if_pos zero] at after
  obtain ⟨rc,ready⟩ := after.move (j:=52) entry 0 24 (by decide) rfl (by decide)
  have restore : AfterCursor initial 52 _ := ⟨ready.pc,ready.running,ip.saved,ip.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,kept,_,_⟩ := finish entry restore
  have value : (portSelected initial s v6).readReg64 (.gpr 24) =
      s.readReg64 (.gpr 24) ||| s.readReg64 .x0 := by cases v6 <;> rfl
  have returned : t.readReg64 .x0 = Discv5.EntrySet.ARM64.returnCode (afterAddress initial v6).1 := by
    rw [code]
    exact (write_same _ 0 _ _ (by decide)).trans (by rw [value,ip.statusRegister,BitVec.zero_or,ip.resultCode])
  have mem : t.mem = s.mem := memory
  have finalResult : Result initial t := by
    unfold Result
    rw [one_entry_update v6 known zero,mem]
    exact ⟨returned.trans (result_code _),ip.countWord,ip.tableContents,ip.frame⟩
  refine ⟨t,?_,pc,live,sp,finalResult,kept,mem⟩
  simpa only [List.append_assoc] using prefixRun.append (rc.append tail)

theorem zero_port_run {s : State} (entry : Entry s) (checked : Equal Discv5.EntrySet.ARM64.requirements)
    (v6 : Bool) (known : family s = if v6 then 6#64 else 4#64) (zero : port s = 0#64) :
    ∃ t events, Completed s t events ∧ Result s t ∧ t.sp = s.sp ∧ events.length ≤ 6600 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  obtain ⟨a,ca⟩ := configure entry
  obtain ⟨b,cb⟩ := dispatch entry ca
  obtain ⟨u,ipEvents,c,done,count,_⟩ := address_call entry checked v6 known cb
  obtain ⟨t,d,pc,live,sp,result,kept,_⟩ := zero_port_finish entry v6 known zero done
  have run := (prologue entry).append (a.append (b.append (c.append d)))
  refine ⟨t,_,⟨run,pc,live⟩,result,sp,?_,kept⟩
  simp only [setupEvents,saveEvents,dispatchEvents,ipPrefixEvents,portSetupEvents,portDecisionEvents,
    finishTrace,restoreTrace,List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range]
  by_cases f : family s = 4#64 <;> cases v6 <;> simp [f] <;> omega

end Discv5.SetEndpoint.ARM64
