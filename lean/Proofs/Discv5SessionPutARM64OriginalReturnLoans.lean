import Proofs.Discv5SessionPutARM64EntrySecondReplayLoans
import Proofs.Discv5SessionPutARM64AfterSecondEvents
import Proofs.Discv5SessionPutARM64WriteReadyOriginal
import Proofs.Discv5SessionPutARM64AfterSecondReturn
import Proofs.Discv5SessionPutARM64OriginalReturnPC
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind.ARM64
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem entry_public_return_from_original_loans {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (0 : Site)) (pb : b.pc = sitePC base (0 : Site))
    (stops : ∀ i : Site, i.val ≤ 14 → sitePC base i ≠ stop)
    (lowerA : 96 ≤ a.sp.toNat) (lowerB : 96 ≤ b.sp.toNat)
    (alignedA : a.sp.toNat % 16 = 0) (alignedB : b.sp.toNat % 16 = 0)
    (separateA : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (separateB : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 (sitePC base i + BitVec.ofNat 64 j))
    (writableA : ∀ k < 12, a.mem.canWrite ((Discv5.Bucket.ARM64.stack a).base + BitVec.ofNat 64 (8*k)) 8 = true)
    (writableB : ∀ k < 12, b.mem.canWrite ((Discv5.Bucket.ARM64.stack b).base + BitVec.ofNat 64 (8*k)) 8 = true)
    (apartA : PublicInputsOutside a) (apartB : PublicInputsOutside b)
    (entryA : Discv5.SessionFind.ARM64.Entry (findEntryProxy base a))
    (entryB : Discv5.SessionFind.ARM64.Entry (findEntryProxy base b))
    (findApartA : ∀ v, v.pc = sitePC base (15 : Site) → ∀ (i : Discv5.SessionFind.ARM64.Site) j, j < 4 → ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 (Discv5.SessionFind.ARM64.sitePC (linkedFind v).pc i+BitVec.ofNat 64 j))
    (findApartB : ∀ v, v.pc = sitePC base (15 : Site) → ∀ (i : Discv5.SessionFind.ARM64.Site) j, j < 4 → ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 (Discv5.SessionFind.ARM64.sitePC (linkedFind v).pc i+BitVec.ofNat 64 j))
    (compareApartA : ∀ v, v.pc = sitePC base (15 : Site) → ∀ i, i < Discv5.Model.ByteEqual.Image.arm64Words.length → ∀ j < 4, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 (Discv5.SessionFind.ARM64.target (linkedFind v).pc+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j))
    (compareApartB : ∀ v, v.pc = sitePC base (15 : Site) → ∀ i, i < Discv5.Model.ByteEqual.Image.arm64Words.length → ∀ j < 4, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 (Discv5.SessionFind.ARM64.target (linkedFind v).pc+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j))
    (outside : sitePC base (15 : Site) ≠ stop)
    (findStopA : ∀ v, v.pc = sitePC base (15 : Site) → ¬Discv5.SessionFind.ARM64.CodeRegion (linkedFind v) stop)
    (findStopB : ∀ v, v.pc = sitePC base (15 : Site) → ¬Discv5.SessionFind.ARM64.CodeRegion (linkedFind v) stop)
    (findSepA : ∀ v, v.pc = sitePC base (15 : Site) → v.sp = (Discv5.Bucket.ARM64.stack a).base → ∀ (i : Site) (j : Nat), j < 4 → ¬(Discv5.SessionFind.ARM64.stack (linkedFind v)).Contains (sitePC base i+BitVec.ofNat 64 j))
    (findSepB : ∀ v, v.pc = sitePC base (15 : Site) → v.sp = (Discv5.Bucket.ARM64.stack b).base → ∀ (i : Site) (j : Nat), j < 4 → ¬(Discv5.SessionFind.ARM64.stack (linkedFind v)).Contains (sitePC base i+BitVec.ofNat 64 j))
    (selectStops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 37 → sitePC base i ≠ stop)
    (firstA : Discv5.Copy.ARM64.Entry (firstCopyProxy base a)) (firstB : Discv5.Copy.ARM64.Entry (firstCopyProxy base b))
    (framePolicyA : CopyFramePolicy (sitePC base (38 : Site)+(-7112#64)) (sitePC base (38 : Site)+4#64) (selectedAtEntry a) (a.readReg64 .x1)
      (fun x => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x))
    (framePolicyB : CopyFramePolicy (sitePC base (38 : Site)+(-7112#64)) (sitePC base (38 : Site)+4#64) (selectedAtEntry b) (b.readReg64 .x1)
      (fun x => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x))
    (pub : EntryPublicEq base a b)
    (copyOutside : sitePC base (38 : Site) ≠ stop)
    (copyStopA : ∀ (v : State), v.pc = sitePC base (38 : Site) → ¬Discv5.Copy.ARM64.Within ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-7112#64))).pc 48 stop)
    (copyStopB : ∀ (v : State), v.pc = sitePC base (38 : Site) → ¬Discv5.Copy.ARM64.Within ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-7112#64))).pc 48 stop)
    (putApartA : ∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 32 (sitePC base i+BitVec.ofNat 64 j))
    (putApartB : ∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 32 (sitePC base i+BitVec.ofNat 64 j))
    (setupStops : ∀ i : Site, 39 ≤ i.val → i.val ≤ 41 → sitePC base i ≠ stop)
    (secondA : Discv5.Copy.ARM64.Entry (secondCopyProxy base a)) (secondB : Discv5.Copy.ARM64.Entry (secondCopyProxy base b))
    (secondPolicyA : CopyFramePolicy (sitePC base (42 : Site)+(-7128#64)) (sitePC base (42 : Site)+4#64) (selectedAtEntry a+32#64) (a.readReg64 .x2)
      (fun x => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack a).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 32 x))
    (secondPolicyB : CopyFramePolicy (sitePC base (42 : Site)+(-7128#64)) (sitePC base (42 : Site)+4#64) (selectedAtEntry b+32#64) (b.readReg64 .x2)
      (fun x => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack b).base 96 x ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 32 x))
    (outside2 : sitePC base (42 : Site) ≠ stop)
    (copyStop2A : ∀ (v : State), v.pc = sitePC base (42 : Site) → ¬Discv5.Copy.ARM64.Within ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-7128#64))).pc 48 stop)
    (copyStop2B : ∀ (v : State), v.pc = sitePC base (42 : Site) → ¬Discv5.Copy.ARM64.Within ((v.writeReg64 .lr (v.pc+4#64)).setPC (v.pc+(-7128#64))).pc 48 stop)
    (writeA : WriteReady base stop (writeEntryProxy a (selectedAtEntry a)))
    (writeB : WriteReady base stop (writeEntryProxy b (selectedAtEntry b)))
    (writeSafeA : WriteSafety base a (selectedAtEntry a) (fun x => ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base a)).Contains x ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry a) 64 x))
    (writeSafeB : WriteSafety base b (selectedAtEntry b) (fun x => ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base b)).Contains x ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry b) 64 x))
    (abiA : ABISafety base a) (abiB : ABISafety base b) :
    ∃ trace za zb, Replay base stop a trace za ∧ Replay base stop b trace zb ∧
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
        ua.sp = (Discv5.Bucket.ARM64.stack a).base) ∧
      za.pc = a.readReg64 .lr ∧ zb.pc = b.readReg64 .lr ∧ za.readReg64 .x0 = zb.readReg64 .x0 := by
  obtain ⟨head,ta,tb,mid,ua,ub,runA,runB,copyA,copyB,secondpcA,secondpcB,seconddst,secondsrc,secondsize,priorLoans,secondLoans,uapc,ubpc,aliveA,aliveB,k21a,k21b,k22a,k22b,k23a,k23b,k28a,k28b,spA,spB,_,_,_,_,frameA,frameB,keptA,keptB,eq23,eq21,eq22,eq28,same⟩ :=
    entry_public_second_copy_replayed_loans la lb ra rb pa pb stops lowerA lowerB alignedA alignedB separateA separateB writableA writableB apartA apartB entryA entryB findApartA findApartB compareApartA compareApartB outside findStopA findStopB findSepA findSepB selectStops firstA firstB framePolicyA framePolicyB pub copyOutside copyStopA copyStopB putApartA putApartB setupStops secondA secondB secondPolicyA secondPolicyB outside2 copyStop2A copyStop2B
  have readyA := write_ready_from_original_state a ua (selectedAtEntry a) writeA spA k21a k22a k23a k28a frameA writeSafeA
  have readyB := write_ready_from_original_state b ub (selectedAtEntry b) writeB spB k21b k22b k23b k28b frameB writeSafeB
  obtain ⟨tail,za,zb,writeRunA,writeRunB,tailEq,tailEq2,zapc,zbpc,ret⟩ :=
    after_second_copy_return_events uapc ubpc aliveA aliveB keptA keptB same eq23 eq21 eq22 eq28 readyA readyB
  have lrA := final_pc_from_original a ua la ra pa stops lowerA alignedA separateA writableA spA k23a frameA abiA
  have lrB := final_pc_from_original b ub lb rb pb stops lowerB alignedB separateB writableB spB k23b frameB abiB
  exact ⟨head++mid++tail,za,zb,(runA.append copyA).append writeRunA,(runB.append copyB).append writeRunB,⟨ta,tb,ua,ub,head,mid,tail,rfl,runA,runB,copyA,copyB,secondpcA,secondpcB,seconddst,secondsrc,secondsize,writeRunA,writeRunB,priorLoans,secondLoans,tailEq,tailEq2,readyA,readyB,uapc,ubpc,aliveA,aliveB,k21a,k22a,k23a,k28a,spA⟩,zapc.trans lrA,zbpc.trans lrB,ret⟩
end Discv5.SessionPut.ARM64
