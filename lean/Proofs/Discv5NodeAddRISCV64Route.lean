import Proofs.Discv5NodeAddRISCV64FitsChecked
import Proofs.Discv5NodeAddRISCV64BucketChecked
import Proofs.Discv5NodeAddRISCV64Found
import Proofs.Discv5NodeAddEthLib

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem route_before_found {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (accepted : (EndpointResult p s).1 ≠ 0)
    (notLocal : (tableView p s).localId ≠ (decodedRecord p s enr).id) :
    ∃ u trace, Replay base (continuation s) s trace u ∧ trace.length ≤ 133877 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (resumePC base 76) ∧
      u.regs.get? .x10 = some (((selectedSlot p s enr).map (slotAddress (tableView p s))).getD 0) ∧
      (SafeReplay p s base s trace u ∧ PeerReplay p s base s trace u) := by
  obtain ⟨r,_,endp,eLen,ep,atEndPoint,_,epCert⟩ := endpoint_checked entry
  rw [if_neg accepted] at atEndPoint
  obtain ⟨r2,_,afterId,iLen,identity,atFind,_,idCert⟩ := identity_checked entry ep atEndPoint
  rw [if_neg notLocal] at atFind
  obtain ⟨u,_,afterFind,fLen,ready,loc,value,findCert⟩ := search_checked entry identity atFind
  refine ⟨u,_,endp.append (afterId.append afterFind),?_,ready,loc,value,epCert.1.append (idCert.1.append findCert.1),
    epCert.2.append (idCert.2.append findCert.2)⟩
  simp only [List.length_append]
  omega

theorem route_absent {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (accepted : (EndpointResult p s).1 ≠ 0)
    (notLocal : (tableView p s).localId ≠ (decodedRecord p s enr).id)
    (absent : selectedSlot p s enr = none) :
    ∃ u trace, Replay base (continuation s) s trace u ∧ trace.length ≤ 133879 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (base + 122#64) ∧
      (SafeReplay p s base s trace u ∧ PeerReplay p s base s trace u) := by
  obtain ⟨v,_,before,bLen,ready,loc,value,priorCert⟩ := route_before_found entry accepted notLocal
  rw [absent] at value
  obtain ⟨u,_,present,selected,sLen,frame,atBucket,_,mem,kept,branchCert,_⟩ := found_branch entry ready.frame ready.stack loc value
  refine ⟨u,_,before.append selected,by rw [List.length_append,sLen]; omega,ready.preserve frame mem (present ready.present) ?_,atBucket,priorCert.1.append branchCert.1,priorCert.2.append branchCert.2⟩
  intro r fixed
  exact kept r (by rcases fixed with rfl | rfl | rfl | rfl <;> simp)

theorem known_sequence {p : Placement} {s v : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s v)
    (loc : v.regs.get? .PC = some (resumePC base 76))
    (present : selectedSlot p s enr = some i)
    (value : v.regs.get? .x10 = some (slotAddress (tableView p s) i)) :
    ∃ u trace, Replay base (continuation s) v trace u ∧ trace.length = 5 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (if ((tableView p s).slots i).sequence.toNat < enr.seq.toNat then base + 98#64 else base + 324#64) ∧
      u.regs.get? .x19 = some (slotAddress (tableView p s) i) ∧
      u.regs.get? .x10 = some (slotAddress (tableView p s) i) ∧
      (SafeReplay p s base v trace u ∧ PeerReplay p s base v trace u) ∧
      trace = foundBranchTrace base ++ sequenceBranchTrace base (slotAddress (tableView p s) i) (enrBase s) := by
  let slot := slotAddress (tableView p s) i
  have fit := selected_slot_bound present
  obtain ⟨valid,alignment,nonzero,within⟩ := slot_region entry fit
  obtain ⟨mid,_,stillPresent,branch,brLen,frame,atSeq,address,mem,kept,branchCert,branchTrace⟩ := found_branch entry ready.frame ready.stack loc value
  rw [if_neg nonzero] at atSeq
  have midReady := ready.preserve frame mem (stillPresent ready.present)
    (fun r fixed => kept r (by rcases fixed with rfl | rfl | rfl | rfl <;> simp))
  have span : SpanOf (Readable p s) (slot + 112#64) 8 := by
    intro j width
    refine ⟨tableLoan p s,by simp [readRegions],within _ ?_⟩
    rw [BitVec.add_assoc]
    change (⟨slot,448⟩ : Region).Contains (slot + (BitVec.ofNat 64 112 + BitVec.ofNat 64 j))
    rw [← BitVec.ofNat_add]
    exact offset_in_region valid (show 112 + j < 448 by omega)
  obtain ⟨u,_,stillPresent,seq,seqLen,post,afterSeq,same,reg,seqCert,seqTrace⟩ :=
    sequence_branch entry midReady.frame midReady.stack atSeq address midReady.enr span alignment
  rw [midReady.stackOnly.slotWord entry fit (off := 112) (by decide)] at afterSeq
  change u.regs.get? .PC = some (if ((tableView p s).slots i).sequence.toNat < enr.seq.toNat
    then base + 98#64 else base + 324#64) at afterSeq
  refine ⟨u,_,branch.append seq,by simp only [List.length_append,brLen,seqLen],midReady.preserve post same (stillPresent midReady.present) ?_,
    afterSeq,(reg .x19 (by simp)).trans address,(reg .x10 (by simp)).trans ((kept .x10 (by simp)).trans value),
    ⟨branchCert.1.append seqCert.1,branchCert.2.append seqCert.2⟩,by rw [branchTrace,seqTrace]⟩
  intro r fixed
  exact reg r (by rcases fixed with rfl | rfl | rfl | rfl <;> simp)

theorem route_present {p : Placement} {s : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (accepted : (EndpointResult p s).1 ≠ 0)
    (notLocal : (tableView p s).localId ≠ (decodedRecord p s enr).id)
    (present : selectedSlot p s enr = some i)
    (fresh : ((tableView p s).slots i).sequence.toNat < enr.seq.toNat) :
    ∃ u trace, Replay base (continuation s) s trace u ∧ trace.length ≤ 133882 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (base + 98#64) ∧ u.regs.get? .x19 = some (slotAddress (tableView p s) i) ∧
      (SafeReplay p s base s trace u ∧ PeerReplay p s base s trace u) := by
  obtain ⟨v,_,before,bLen,ready,loc,value,priorCert⟩ := route_before_found entry accepted notLocal
  rw [present] at value
  obtain ⟨u,_,guard,length,post,next,slot,_,cert,_⟩ := known_sequence entry ready loc present value
  rw [if_pos fresh] at next
  exact ⟨u,_,before.append guard,by rw [List.length_append,length]; omega,post,next,slot,
    priorCert.1.append cert.1,priorCert.2.append cert.2⟩

/-- Platform bridge at the actual prepared child entry. -/
def FitsPlatform (p : Placement) (s : Machine) (base : Address) : Prop :=
  ∀ t, Frame p s t → FitsLoans p s t → Discv5.IPFits.RISCV64.Boundary p t (childPC base .fits)

theorem route_known_fits_exact {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t)
    (accepted : (EndpointResult p s).1 ≠ 0) (fit : i < 442)
    (pc : t.regs.get? .PC = some (base + 98#64))
    (slotReg : t.regs.get? .x19 = some (slotAddress (tableView p s) i))
    (platform : FitsPlatform p s base) :
    let slot := slotAddress (tableView p s) i
    let allowed := fits (tableView p s) (EndpointResult p s).2 (((tableView p s).slots i).bucket.zeroExtend 64) slot
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 95155 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (if allowed then base + 248#64 else base + 324#64) ∧
      u.regs.get? .x10 = some slot ∧ u.regs.get? .x19 = some slot ∧
      (FitsTraceEvidence → SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧
      ∃ entered returned events, FitsCallTrace p s entered returned base (((tableView p s).slots i).bucket.zeroExtend 64) slot events ∧
        entered.regs.get? .x1 = some (resumePC base 108) ∧
        trace = knownFitsPrepareTrace base slot ++ (events.map fitsAccess ++ knownFitsBranchTrace base allowed) := by
  let slot := slotAddress (tableView p s) i
  obtain ⟨valid,_,_,inside⟩ := slot_region entry fit
  have bucketSpan : SpanOf (Readable p s) (slot + 105#64) 1 := by
    intro j width
    have zero : j = 0 := by omega
    subst j
    refine ⟨tableLoan p s,by simp [readRegions],inside _ ?_⟩
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact offset_in_region valid (show 105 < 448 by decide)
  obtain ⟨v,_,prep,prepLen,frame,present,atChild,ra,ctx,candidate,bucket,exclude,mem,fixed,prepCert,prepExact⟩ :=
    existing_fits_prepared entry ready.frame ready.present pc ready.stack ready.context slotReg bucketSpan
  have childReady := ready.preserve frame mem present
    (fun r saved => fixed r (by rcases saved with rfl | rfl | rfl | rfl <;> simp))
  have loans := fits_loans entry frame childReady.stack ctx candidate
  rw [ready.stackOnly.slotByte entry fit (j := 105) (by decide)] at bucket
  change v.regs.get? .x12 = some (((tableView p s).slots i).bucket.zeroExtend 64) at bucket
  obtain ⟨w,_,answer,run,after,runLen,atRet,value,allowed,kept,callCert,events,childTrace,callExact⟩ :=
    checked_fits_call entry childReady accepted atChild ra ctx candidate bucket exclude (.inl rfl) (platform v frame loans)
  have old : w.regs.get? .x19 = some slot :=
    (kept 4 (by decide)).trans ((fixed .x19 (by simp)).trans slotReg)
  obtain ⟨u,_,present,branch,branchLen,post,atCopy,r10,same,regs,branchCert,branchExact⟩ := existing_fits_branch entry after.frame after.stack atRet value old
  have selected : (if answer = 0#64 then base + 324#64 else base + 248#64) =
      (if fits (tableView p s) (EndpointResult p s).2 (((tableView p s).slots i).bucket.zeroExtend 64) slot
        then base + 248#64 else base + 324#64) := by
    by_cases zero : answer = 0#64
    · have deny : fits (tableView p s) (EndpointResult p s).2 (((tableView p s).slots i).bucket.zeroExtend 64) slot = false := by
        simpa [zero] using allowed.symm
      simp [zero,deny]
    · have permit : fits (tableView p s) (EndpointResult p s).2 (((tableView p s).slots i).bucket.zeroExtend 64) slot = true := by
        exact allowed.symm.trans (bne_iff_ne.mpr zero)
      simp [zero,permit]
  refine ⟨u,_,prep.append (run.append branch),by simp only [List.length_append,prepLen]; omega,after.preserve post same (present after.present) ?_,
    atCopy.trans (congrArg some selected),r10,(regs .x19 (by simp)).trans old,(fun evidence =>
      ⟨prepCert.1.append ((callCert evidence).1.append branchCert.1),
        prepCert.2.append ((callCert evidence).2.append branchCert.2)⟩),v,w,events,childTrace,ra,?_⟩
  · intro r saved
    exact regs r (by rcases saved with rfl | rfl | rfl | rfl <;> simp)
  · rw [prepExact,callExact,branchExact,allowed]

theorem route_known_fits {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t)
    (accepted : (EndpointResult p s).1 ≠ 0) (fit : i < 442)
    (pc : t.regs.get? .PC = some (base + 98#64))
    (slotReg : t.regs.get? .x19 = some (slotAddress (tableView p s) i))
    (platform : FitsPlatform p s base) :
    let slot := slotAddress (tableView p s) i
    let allowed := fits (tableView p s) (EndpointResult p s).2 (((tableView p s).slots i).bucket.zeroExtend 64) slot
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 95155 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (if allowed then base + 248#64 else base + 324#64) ∧
      u.regs.get? .x10 = some slot ∧ u.regs.get? .x19 = some slot ∧
      (FitsTraceEvidence → SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) := by
  obtain ⟨u, trace, run, length, post, next, value, slot, cert, _⟩ :=
    route_known_fits_exact entry ready accepted fit pc slotReg platform
  exact ⟨u, trace, run, length, post, next, value, slot, cert⟩

theorem route_new_fits {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t)
    (accepted : (EndpointResult p s).1 ≠ 0)
    (pc : t.regs.get? .PC = some (base + 122#64))
    (platform : FitsPlatform p s base) :
    let bucket := bucketValue p s enr
    let allowed := fits (tableView p s) (EndpointResult p s).2 bucket 0
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 95506 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (if allowed then base + 148#64 else base + 324#64) ∧
      u.regs.get? .x20 = some bucket ∧ (allowed = false → u.regs.get? .x10 = some 0#64) ∧
      (FitsTraceEvidence → SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧
      ∃ bucketIn bucketOut bucketEvents, BucketCallTrace p s bucketIn bucketOut base bucketEvents ∧
      ∃ fitsIn fitsOut fitsEvents, FitsCallTrace p s fitsIn fitsOut base bucket 0 fitsEvents ∧
        fitsIn.regs.get? .x1 = some (resumePC base 142) ∧
        trace = bucketPrepareTrace base (scratchBase s) ++
          (bucketAccesses bucketEvents ++ (newFitsPrepareTrace base ++
            (fitsEvents.map fitsAccess ++ [quietEvent base ⟨55,by decide⟩]))) := by
  obtain ⟨v,_,computed,computeLen,valueReady,atCall,value,bucketCert,bucketIn,bucketEvents,bucketCall,bucketExact⟩ := bucket_checked entry ready pc
  obtain ⟨w,_,prep,prepLen,frame,present,atChild,ra,ctx,candidate,label,exclude,r20,mem,fixed,prepCert,prepExact⟩ :=
    fresh_fits_prepared entry valueReady.frame valueReady.present atCall valueReady.stack valueReady.context value
  have childReady := valueReady.preserve frame mem present
    (fun r saved => fixed r (by rcases saved with rfl | rfl | rfl | rfl <;> simp))
  have loans := fits_loans entry frame childReady.stack ctx candidate
  obtain ⟨x,_,result,run,state,runLen,atRet,resultReg,allowed,kept,callCert,fitsEvents,fitsCall,callExact⟩ :=
    checked_fits_call entry childReady accepted atChild ra ctx candidate label exclude (.inr rfl) (platform w frame loans)
  obtain ⟨⟨_,⟨branch,branchPeer⟩,branchLen,branchExact⟩,post,loc⟩ := fresh_fits_branch entry state.frame state.stack atRet resultReg
  let dest := if result = 0#64 then base + 324#64 else base + 148#64
  let u := branchState x dest
  have regs (r : Register) (first : r ≠ .PC) (second : r ≠ .nextPC) :
      u.regs.get? r = x.regs.get? r :=
    (read_put_other _ _ _ _ first).trans (read_put_other _ _ _ _ second)
  have selection : dest = (if fits (tableView p s) (EndpointResult p s).2 (bucketValue p s enr) 0
      then base + 148#64 else base + 324#64) := by
    dsimp only [dest]
    by_cases zero : result = 0#64
    · have deny : fits (tableView p s) (EndpointResult p s).2 (bucketValue p s enr) 0 = false := by
        simpa [zero] using allowed.symm
      rw [deny]
      simp [zero]
    · have permit : fits (tableView p s) (EndpointResult p s).2 (bucketValue p s enr) 0 = true := by
        exact allowed.symm.trans (bne_iff_ne.mpr zero)
      rw [permit]
      simp [zero]
  refine ⟨u,_,computed.append (prep.append (run.append branch.replay)),by simp only [List.length_append,prepLen,branchLen]; omega,
    state.preserve post rfl (state.present.branch _) ?_,loc.trans (congrArg some selection),
    (regs .x20 (by decide) (by decide)).trans ((kept 5 (by decide)).trans r20),?_,(fun evidence =>
      ⟨bucketCert.1.append (prepCert.1.append ((callCert evidence).1.append branch)),
        bucketCert.2.append (prepCert.2.append ((callCert evidence).2.append branchPeer))⟩),bucketIn,v,bucketEvents,bucketCall,w,x,fitsEvents,fitsCall,ra,?_⟩
  · intro r fixed
    rcases fixed with rfl | rfl | rfl | rfl <;> exact regs _ (by decide) (by decide)
  · intro denied
    have answer := allowed.trans denied
    have zero : result = 0#64 := by simpa using answer
    exact (regs .x10 (by decide) (by decide)).trans (resultReg.trans (congrArg some zero))

  · rw [bucketExact,prepExact,callExact,branchExact,List.append_assoc]

theorem reference_projection {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    udpProjection enr = .ok (EndpointResult p s) := by
  obtain ⟨_,_,_,_,layout⟩ := entry.endpointFields
  exact udp_projection_eq layout

end Discv5.NodeAdd.RISCV64
