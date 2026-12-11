import Proofs.Discv5NodeAddRISCV64Search
import Proofs.Discv5NodeAddRISCV64Return

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.SetEndpoint.RISCV64 (mappedBytes_congr_at aligned_add)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem prepared_return {p : Placement} {s u : Machine} {base status : Address} {condition : Prop}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s u)
    (ran : ∃ trace, Replay base (continuation s) s trace u ∧ trace.length ≤ 249985 ∧
      (condition → SafeReplay p s base s trace u ∧ PeerReplay p s base s trace u))
    (preserved : StackFrame p s u) (saved : SavedImage p s u)
    (atReturn : u.regs.get? .PC = some (base + 324#64))
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (value : u.regs.get? .x10 = some status) :
    ∃ final trace, Completed base s final trace ∧ trace.length ≤ 250000 ∧ Frame p s final ∧ StackFrame p s final ∧
      final.regs.get? .x10 = some status ∧ final.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr final i = savedGpr s i) ∧
      (condition → SafeReplay p s base s trace final ∧ PeerReplay p s base s trace final) := by
  obtain ⟨head,front,headLen,safety⟩ := ran
  obtain ⟨f, tail, epilogue, tailLen, finalFrame, returned, finalStatus, finalStack, finalSaved, finalMemory, tailCert⟩ :=
    exit_node_add entry frame atReturn sp saved
  refine ⟨f,head ++ tail,⟨front.append epilogue,returned⟩,by rw [List.length_append,tailLen]; omega,finalFrame,?_,
    finalStatus.trans value,finalStack,finalSaved,fun valid =>
      ⟨(safety valid).1.append tailCert.1,(safety valid).2.append tailCert.2⟩⟩
  intro a denied
  rw [finalMemory]
  exact preserved a denied

theorem no_endpoint_or_self_return {p : Placement} {s : Machine} {base : Address} {condition : Prop}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (rejected : (EndpointResult p s).1 = 0 ∨ (tableView p s).localId = (decodedRecord p s enr).id) :
    ∃ final trace, Completed base s final trace ∧ trace.length ≤ 250000 ∧ Frame p s final ∧ StackFrame p s final ∧
      final.regs.get? .x10 = some 0#64 ∧ final.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr final i = savedGpr s i) ∧
      (condition → SafeReplay p s base s trace final ∧ PeerReplay p s base s trace final) := by
  obtain ⟨u,_,head,hLen,ready,pc,value,firstCert⟩ := endpoint_checked entry
  by_cases zero : (EndpointResult p s).1 = 0
  · rw [if_pos zero] at pc
    exact prepared_return entry ready.frame ⟨_,head,by omega,fun _ => firstCert⟩ ready.stackOnly ready.saved pc ready.stack (value.trans (congrArg some zero))
  · rw [if_neg zero] at pc
    have same := rejected.resolve_left zero
    obtain ⟨v,_,tail,tLen,rest,atExit,result,lastCert⟩ := identity_checked entry ready pc
    rw [if_pos same] at atExit
    exact prepared_return entry rest.frame ⟨_,head.append tail,by rw [List.length_append]; omega,
      fun _ => ⟨firstCert.1.append lastCert.1,firstCert.2.append lastCert.2⟩⟩ rest.stackOnly rest.saved atExit rest.stack result

theorem rejected_certified {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (rejected : (EndpointResult p s).1 = 0 ∨ (tableView p s).localId = (decodedRecord p s enr).id)
    : ∃ t events, SafeReplay p s base s events t ∧ PeerReplay p s base s events t ∧
      t.regs.get? .PC = some (continuation s) := by
  obtain ⟨a,_,_,_,ready,pc,_,beginning⟩ := endpoint_checked entry
  have finish {current : Machine} {trace : List Discv5.Bucket.RISCV64.Access}
      (front : SafeReplay p s base s trace current ∧ PeerReplay p s base s trace current) (prepared : PreparedState p s current)
      (exit : current.regs.get? .PC = some (base + 324#64)) :
      ∃ t events, SafeReplay p s base s events t ∧ PeerReplay p s base s events t ∧
        t.regs.get? .PC = some (continuation s) := by
    obtain ⟨t,_,_,_,_,returned,_,_,_,_,suffix⟩ :=
      exit_node_add entry prepared.frame exit prepared.stack prepared.saved
    exact ⟨t,_,front.1.append suffix.1,front.2.append suffix.2,returned⟩
  by_cases zero : (EndpointResult p s).1 = 0
  · rw [if_pos zero] at pc
    exact finish beginning ready pc
  · rw [if_neg zero] at pc
    obtain ⟨b,_,_,_,after,atExit,_,suffix⟩ := identity_checked entry ready pc
    rw [if_pos (rejected.resolve_left zero)] at atExit
    exact finish ⟨beginning.1.append suffix.1,beginning.2.append suffix.2⟩ after atExit

theorem rejected_prefix_safety {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (rejected : (EndpointResult p s).1 = 0 ∨ (tableView p s).localId = (decodedRecord p s enr).id)
    {u : Machine} {pre : List Discv5.Bucket.RISCV64.Access}
    (part : Replay base (continuation s) s pre u) :
    stackSafe s u ∧ (∀ e ∈ pre, EventGranted p s base e) ∧ Frame p s u ∧
    (u.regs.get? .PC ≠ some (continuation s) → ∃ e v, NativeStep base u e v ∧ EventGranted p s base e) := by
  obtain ⟨t,trace,complete,_,returned⟩ := rejected_certified entry rejected
  obtain ⟨⟨stack,frame⟩,grants,next⟩ := complete.prefixSafety returned part
  exact ⟨stack,grants,frame,next⟩

theorem stale_return {p : Placement} {s : Machine} {base : Address} {condition : Prop}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (endpoint : (EndpointResult p s).1 ≠ 0)
    (notLocal : (tableView p s).localId ≠ (decodedRecord p s enr).id)
    {i : Nat} (selected : selectedSlot p s enr = some i)
    (stale : enr.seq.toNat ≤ ((tableView p s).slots i).sequence.toNat) :
    ∃ final trace, Completed base s final trace ∧ trace.length ≤ 250000 ∧ Frame p s final ∧ StackFrame p s final ∧
      final.regs.get? .x10 = some (slotAddress (tableView p s) i) ∧ final.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ j < 13, savedGpr final j = savedGpr s j) ∧
      (condition → SafeReplay p s base s trace final ∧ PeerReplay p s base s trace final) := by
  obtain ⟨a,_,head,hLen,ready,pc,_,firstCert⟩ := endpoint_checked entry
  rw [if_neg endpoint] at pc
  obtain ⟨b,_,identity,iLen,identified,searchAt,_,idCert⟩ := identity_checked entry ready pc
  rw [if_neg notLocal] at searchAt
  obtain ⟨c,_,search,sLen,found,afterSearch,result,searchCert⟩ := search_checked entry identified searchAt
  rw [selected] at result
  let slot := slotAddress (tableView p s) i
  change c.regs.get? .x10 = some slot at result
  have fit := selected_slot_bound selected
  obtain ⟨valid,aligned,nonzero,within⟩ := slot_region entry fit
  obtain ⟨d,_,_,choice,cLen,chosen,afterChoice,address,memory,fixed,choiceCert,_⟩ := found_branch entry found.frame found.stack afterSearch result
  rw [if_neg nonzero] at afterChoice
  have span : SpanOf (Readable p s) (slot + 112#64) 8 := by
    intro j width
    refine ⟨tableLoan p s,by simp [readRegions],within _ ?_⟩
    rw [BitVec.add_assoc]
    change (⟨slot,448⟩ : Region).Contains (slot + (BitVec.ofNat 64 112 + BitVec.ofNat 64 j))
    rw [← BitVec.ofNat_add]
    exact offset_in_region valid (show 112 + j < 448 by omega)
  obtain ⟨f,_,_,guard,gLen,state,atExit,guardMem,guardRegs,seqCert,_⟩ :=
    sequence_branch entry chosen ((fixed .x2 (by simp)).trans found.stack) afterChoice address ((fixed .x9 (by simp)).trans found.enr) span aligned
  have same : mappedBytes (view p d) (slot + 112#64) 8 = ((tableView p s).slots i).sequence := by
    change mappedBytes (view p d) (slot + 112#64) 8 = mappedBytes (view p s) (slot + 112#64) 8
    apply mappedBytes_congr_at
    intro j width
    rw [BitVec.add_assoc]
    change (view p d).byteAt (slot + (BitVec.ofNat 64 112 + BitVec.ofNat 64 j)) = _
    rw [← BitVec.ofNat_add]
    have before : view p d = view p c := by unfold view; rw [memory]
    rw [before]
    exact found.stackOnly.slotByte entry fit (by omega)
  rw [same,if_neg (Nat.not_lt.mpr stale)] at atExit
  have finalMem := guardMem.trans memory
  refine prepared_return entry state ⟨_,head.append (identity.append (search.append (choice.append guard))),by simp only [List.length_append,cLen,gLen]; omega,fun _ =>
      ⟨firstCert.1.append (idCert.1.append (searchCert.1.append (choiceCert.1.append seqCert.1))),
        firstCert.2.append (idCert.2.append (searchCert.2.append (choiceCert.2.append seqCert.2)))⟩⟩
    (fun a denied => by rw [finalMem]; exact found.stackOnly a denied)
    (fun j jFit => ?_) atExit
    ((guardRegs .x2 (by simp)).trans ((fixed .x2 (by simp)).trans found.stack))
    ((guardRegs .x10 (by simp)).trans ((fixed .x10 (by simp)).trans result))
  have original : view p f = view p c := by unfold view; rw [finalMem]
  rw [original]
  exact found.saved j jFit

end Discv5.NodeAdd.RISCV64
