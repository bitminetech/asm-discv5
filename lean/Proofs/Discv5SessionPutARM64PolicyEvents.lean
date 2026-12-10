import Proofs.Discv5SessionPutARM64PrologueLoans
import Proofs.Discv5SessionPutARM64OriginalReturnLoans
import Proofs.Discv5SessionPutARM64PolicyEqual
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind.ARM64
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def EntryEventLoans (base stop : Address) (a b : State) (trace : List Access) (za zb : State) : Prop :=
(∃ (ta tb ua ub : State) (head mid tail : List Access), trace = head ++ mid ++ tail ∧
        Replay base stop a head ta ∧ Replay base stop b head tb ∧
        Replay base stop ta mid ua ∧ Replay base stop tb mid ub ∧
        ta.pc = sitePC base (42 : Site) ∧ tb.pc = sitePC base (42 : Site) ∧
        ta.readReg64 .x0 = selectedAtEntry a+32#64 ∧ ta.readReg64 .x1 = a.readReg64 .x2 ∧ ta.readReg64 .x2 = 32#64 ∧
        Replay base stop ua tail za ∧ Replay base stop ub tail zb ∧
      (∃ (va vb ua ub : State) (head1 mid1 tail1 : List Access), head = head1 ++ mid1 ++ tail1 ∧
        Replay base stop a head1 va ∧ Replay base stop b head1 vb ∧
        va.pc = sitePC base (38 : Site) ∧ vb.pc = sitePC base (38 : Site) ∧
        va.readReg64 .x0 = selectedAtEntry a ∧ va.readReg64 .x1 = a.readReg64 .x1 ∧ va.readReg64 .x2 = 32#64 ∧
        Replay base stop va mid1 ua ∧ Replay base stop vb mid1 ub ∧
        Replay base stop ua tail1 ta ∧ Replay base stop ub tail1 tb ∧
        ImageLoaded base ua.mem ∧
      (∃ (va vb : State) (head0 tail0 : List Access), head1 = head0 ++ tail0 ∧
        Replay base stop a head0 va ∧ Replay base stop b head0 vb ∧
        head0 = prologueEvents a base ++ argEvents base 0 8 ∧
        va.pc = sitePC base (15 : Site) ∧ vb.pc = sitePC base (15 : Site) ∧
        va.sp = (Discv5.Bucket.ARM64.stack a).base ∧ va.readReg64 .x0 = a.readReg64 .x0 ∧
        va.readReg64 .x1 = a.readReg64 .x1 ∧ va.readReg64 .x2 = a.readReg64 .x2 ∧
        Discv5.SessionFind.ARM64.table (linkedFind va) = Discv5.SessionFind.ARM64.table a ∧
        Discv5.SessionFind.ARM64.Entry (linkedFind va) ∧
        (linkedFind va).readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context (linkedFind va) ∧
        ImageLoaded base va.mem ∧ va.status = .Running ∧
      (∃ (ua ub : State) (xa part scan setup : List Access), tail0 = ([observe va (.bl (-236))] ++ xa) ++ part ∧
        part = scan ++ setup ∧
        ImageLoaded base ua.mem ∧ (∃ q, Replay base stop ua part q) ∧
        Discv5.SessionFind.ARM64.Completed (linkedFind va) ua xa ∧
        Discv5.SessionFind.ARM64.Completed (linkedFind vb) ub xa ∧
        (∀ e ∈ xa, Discv5.SessionFind.ARM64.Granted (linkedFind va) e ∧ Discv5.SessionFind.ARM64.Granted (linkedFind vb) e) ∧
        (∀ e ∈ scan, SelectLoan base (ua.mem.read64 (ua.readReg64 (.gpr 28)+8#64)+0x30db0#64) (ua.readReg64 (.gpr 28)+8#64) e) ∧
        (∀ e ∈ scan, SelectLoan base (ub.mem.read64 (ub.readReg64 (.gpr 28)+8#64)+0x30db0#64) (ub.readReg64 (.gpr 28)+8#64) e) ∧
        (∀ e ∈ scan, ∀ addr width, e.read = some (addr,width) → ua.mem.canRead addr width = true ∧ ub.mem.canRead addr width = true) ∧
        scan.length ≤ 2059 ∧
        setup = [⟨sitePC base (35 : Site),none,none⟩,⟨sitePC base (36 : Site),none,none⟩,⟨sitePC base (37 : Site),none,none⟩]) ∧
        True) ∧
      (∃ ca cb : List Discv5.Copy.ARM64.Observation,
        mid1 = [observe va (.bl (-7112))] ++ ca.map copyAccess ∧
        mid1 = [observe vb (.bl (-7112))] ++ cb.map copyAccess ∧
        (∀ e ∈ ca.map copyAccess, CopyLoanGranted ((va.writeReg64 .lr (va.pc+4#64)).setPC (va.pc+(-7112#64))) e) ∧
        (∀ e ∈ cb.map copyAccess, CopyLoanGranted ((vb.writeReg64 .lr (vb.pc+4#64)).setPC (vb.pc+(-7112#64))) e) ∧
        Discv5.Copy.ARM64.Entry ((va.writeReg64 .lr (va.pc+4#64)).setPC (va.pc+(-7112#64))) ∧
        Discv5.Copy.ARM64.Completed ((va.writeReg64 .lr (va.pc+4#64)).setPC (va.pc+(-7112#64))) ua ca ∧ ImageLoaded base va.mem ∧ va.status = .Running) ∧
        tail1 = [⟨sitePC base (39 : Site),none,none⟩,⟨sitePC base (40 : Site),none,none⟩,⟨sitePC base (41 : Site),none,none⟩]) ∧
      (∃ ca cb : List Discv5.Copy.ARM64.Observation,
        mid = [observe ta (.bl (-7128))] ++ ca.map copyAccess ∧
        mid = [observe tb (.bl (-7128))] ++ cb.map copyAccess ∧
        (∀ e ∈ ca.map copyAccess, CopyLoanGranted ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))) e) ∧
        (∀ e ∈ cb.map copyAccess, CopyLoanGranted ((tb.writeReg64 .lr (tb.pc+4#64)).setPC (tb.pc+(-7128#64))) e) ∧
        Discv5.Copy.ARM64.Entry ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))) ∧
        Discv5.Copy.ARM64.Completed ((ta.writeReg64 .lr (ta.pc+4#64)).setPC (ta.pc+(-7128#64))) ua ca ∧ ImageLoaded base ta.mem ∧ ta.status = .Running) ∧
        tail = writeEvents base ua ∧ tail = writeEvents base ub ∧ WriteReady base stop ua ∧ WriteReady base stop ub ∧
        ua.pc = sitePC base (43 : Site) ∧ ub.pc = sitePC base (43 : Site) ∧ ua.status = .Running ∧ ub.status = .Running ∧
        ua.readReg64 (.gpr 21) = a.readReg64 .x3 ∧ ua.readReg64 (.gpr 22) = a.readReg64 .x4 ∧
        ua.readReg64 (.gpr 23) = selectedAtEntry a ∧ ua.readReg64 (.gpr 28) = a.readReg64 .x0 ∧
        ua.sp = (Discv5.Bucket.ARM64.stack a).base)

theorem entry_policy_event_execution {base stop : Address} {a b : State}
    (ha : EntryPolicy base stop a) (hb : EntryPolicy base stop b)
    (pub : EntryPublicEq base a b) :
    ∃ trace za zb, Replay base stop a trace za ∧ Replay base stop b trace zb ∧
      EntryEventLoans base stop a b trace za zb ∧ za.pc = stop ∧ zb.pc = stop := by
  have firstA : Discv5.Copy.ARM64.Entry (firstCopyProxy base a) := copy_proxy_of_access _ _ _ _ _ _ ha.firstAccess
  have firstB : Discv5.Copy.ARM64.Entry (firstCopyProxy base b) := copy_proxy_of_access _ _ _ _ _ _ hb.firstAccess
  have secondA : Discv5.Copy.ARM64.Entry (secondCopyProxy base a) := copy_proxy_of_access _ _ _ _ _ _ ha.secondAccess
  have secondB : Discv5.Copy.ARM64.Entry (secondCopyProxy base b) := copy_proxy_of_access _ _ _ _ _ _ hb.secondAccess
  have writeA : WriteReady base stop (writeEntryProxy a (selectedAtEntry a)) := write_proxy_of_access _ _ ha.writeAccess
  have writeB : WriteReady base stop (writeEntryProxy b (selectedAtEntry b)) := write_proxy_of_access _ _ hb.writeAccess
  have result : ∃ trace za zb, Replay base stop a trace za ∧ Replay base stop b trace zb ∧
      EntryEventLoans base stop a b trace za zb ∧ za.pc = a.readReg64 .lr ∧ zb.pc = b.readReg64 .lr ∧ za.readReg64 .x0 = zb.readReg64 .x0 := by
    apply entry_public_return_from_original_loans ha.loaded hb.loaded ha.running hb.running ha.pc hb.pc
      (fun i hi => ha.stops i (by omega)) ha.lower hb.lower ha.aligned hb.aligned ha.separate hb.separate
      ha.writable hb.writable ha.publicOutside hb.publicOutside ha.findEntry hb.findEntry ?_ ?_ ?_ ?_
      (ha.stops 15 (by decide)) ?_ ?_ ?_ ?_ (fun i lo hi => ha.stops i (by omega))
      firstA firstB ha.firstFramePolicy hb.firstFramePolicy pub (ha.stops 38 (by decide)) ?_ ?_
      ha.putApartOriginal hb.putApartOriginal (fun i lo hi => ha.stops i (by omega)) secondA secondB
      ha.secondFramePolicy hb.secondFramePolicy ha.stop42 ?_ ?_ writeA writeB ha.writeSafety hb.writeSafety
      ha.abiSafety hb.abiSafety
    · intro v vpc; simpa [linkedFind,findEntryProxy,State.setPC,State.writeReg64,vpc] using ha.findSafety.caller
    · intro v vpc; simpa [linkedFind,findEntryProxy,State.setPC,State.writeReg64,vpc] using hb.findSafety.caller
    · intro v vpc; simpa [linkedFind,findEntryProxy,State.setPC,State.writeReg64,vpc] using ha.findSafety.callee
    · intro v vpc; simpa [linkedFind,findEntryProxy,State.setPC,State.writeReg64,vpc] using hb.findSafety.callee
    · intro v vpc; simpa [linkedFind,Discv5.SessionFind.ARM64.CodeRegion,Discv5.SessionFind.ARM64.callerCode,Discv5.SessionFind.ARM64.calleeCode,findEntryProxy,State.setPC,State.writeReg64,vpc] using ha.findStopOriginal
    · intro v vpc; simpa [linkedFind,Discv5.SessionFind.ARM64.CodeRegion,Discv5.SessionFind.ARM64.callerCode,Discv5.SessionFind.ARM64.calleeCode,findEntryProxy,State.setPC,State.writeReg64,vpc] using hb.findStopOriginal
    · intro v _ vsp; simpa [linkedFind,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,vsp] using ha.findSafety.put
    · intro v _ vsp; simpa [linkedFind,Discv5.SessionFind.ARM64.stack,findEntryProxy,State.setPC,State.writeReg64,vsp] using hb.findSafety.put
    · intro v vpc; simpa [State.setPC,State.writeReg64,vpc] using ha.copyStop
    · intro v vpc; simpa [State.setPC,State.writeReg64,vpc] using ha.copyStop
    · intro v vpc; simpa [State.setPC,State.writeReg64,vpc] using ha.copyStop2
    · intro v vpc; simpa [State.setPC,State.writeReg64,vpc] using ha.copyStop2
  obtain ⟨trace,za,zb,runA,runB,loans,pcA,pcB,_⟩ := result
  exact ⟨trace,za,zb,runA,runB,loans,pcA.trans ha.returnStop,pcB.trans hb.returnStop⟩

theorem entry_policy_equal_events {base stop : Address} {a b : State}
    (ha : EntryPolicy base stop a) (hb : EntryPolicy base stop b)
    (pub : EntryPublicEq base a b) :
    ∃ full za zb, Replay base stop a full za ∧ Replay base stop b full zb ∧
      EntryFacts base stop a za full ∧ EntryFacts base stop b zb full ∧
      EntryEventLoans base stop a b full za zb ∧
      za.pc = stop ∧ zb.pc = stop ∧ za.readReg64 .x0 = zb.readReg64 .x0 ∧
      (∀ ua ub xs ys, Replay base stop a xs ua → Replay base stop b ys ub → xs.length = ys.length → xs = ys) ∧
      (∀ ua xs, Replay base stop a xs ua → xs.length < full.length → ∃ i, ua.status = .Running ∧ ua.pc ≠ stop ∧ (program base).fetchMem ua.mem ua.pc = some i) ∧
      (∀ ub ys, Replay base stop b ys ub → ys.length < full.length → ∃ i, ub.status = .Running ∧ ub.pc ≠ stop ∧ (program base).fetchMem ub.mem ub.pc = some i) ∧
      (∀ ua xs, Replay base stop a xs ua → xs.length ≤ full.length) ∧
      (∀ ub ys, Replay base stop b ys ub → ys.length ≤ full.length) := by
  obtain ⟨full,za,zb,runA,runB,factsA,factsB,stopA,stopB,ret,other⟩ := entry_policy_equal ha hb pub
  obtain ⟨events,ea,eb,eventA,eventB,loans,stopEA,stopEB⟩ := entry_policy_event_execution ha hb pub
  obtain ⟨eqA,trA⟩ := replay_completed_unique runA stopA eventA stopEA
  obtain ⟨eqB,_⟩ := replay_completed_unique runB stopB eventB stopEB
  have loans' : EntryEventLoans base stop a b full za zb := by
    rw [eqA,eqB,trA]
    exact loans
  exact ⟨full,za,zb,runA,runB,factsA,factsB,loans',stopA,stopB,ret,other⟩

theorem entry_policy_prologue_prefix {base stop : Address} {s z : State} {trace : List Access}
    (h : EntryPolicy base stop s) (run : Replay base stop s trace z) (done : z.pc = stop) :
    trace.take (prologueEvents s base ++ argEvents base 0 8).length =
      prologueEvents s base ++ argEvents base 0 8 := by
  obtain ⟨t,prologue,_⟩ := entry_to_find_call_trace h.loaded h.running h.pc
    (fun i hi => h.stops i (by omega)) h.lower h.aligned h.separate h.writable
  have bound := replay_bounded_by_stop prologue run done
  obtain ⟨u,preRun,_⟩ := run.prefix (prologueEvents s base ++ argEvents base 0 8).length
  have len : (trace.take (prologueEvents s base ++ argEvents base 0 8).length).length =
      (prologueEvents s base ++ argEvents base 0 8).length := by simp only [List.length_take]; exact Nat.min_eq_left bound
  exact (replay_same_length preRun prologue len).2

end Discv5.SessionPut.ARM64
