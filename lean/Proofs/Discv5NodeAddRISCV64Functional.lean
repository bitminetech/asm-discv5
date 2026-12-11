import Proofs.Discv5NodeAddRISCV64Selection
import Proofs.Discv5NodeAddRISCV64Route
import Proofs.Discv5NodeAddRISCV64Unchanged
import Proofs.Discv5NodeAddRISCV64InstallReturn
import Proofs.Discv5NodeAddRISCV64Native
import Proofs.Discv5NodeAddReference

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.Reference.NodeCount (resultAddress)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def decisionMemory (p : Placement) (s t : Machine) (enr : EthLib.Networking.Enr.Enr) : Decision → Prop
  | .omit | .retain _ => StackFrame p s t
  | .refresh i ep =>
    (∀ j < 448, slotByte p t (slotAddress (tableView p s) i) j =
      setPayload (decodedRecord p s enr) ep (slotByte p s (slotAddress (tableView p s) i)) j) ∧
    mappedBytes (view p t) (stateBase p s + 168#64) 8 = nextRefresh p s ∧
    ∀ physical, ¬RegionOwns p (stack s) physical → ¬SlotOwns p s i physical →
      t.mem[physical.toNat]? = s.mem[physical.toNat]?
  | .install i marker bucket ep =>
    (∀ j < 448, slotByte p t (slotAddress (tableView p s) i) j =
      installSlot (tableView p s) (decodedRecord p s enr) marker bucket ep j) ∧
    mappedBytes (view p t) (stateBase p s + 168#64) 8 = refreshTime (tableView p s) ∧
    ∀ physical, ¬RegionOwns p (stack s) physical → ¬SlotOwns p s i physical →
      ¬RegionOwns p (refreshLoan p s) physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?

def Outcome (p : Placement) (s : Machine) (base : Address) (enr : EthLib.Networking.Enr.Enr) (d : Decision) : Prop :=
  ∃ t trace, Completed base s t trace ∧ trace.length ≤ 250000 ∧ Frame p s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr t i = savedGpr s i) ∧ t.regs.get? .x10 = some (decisionPointer p s d) ∧
    decisionMemory p s t enr d ∧
    (FitsTraceEvidence → SafeReplay p s base s trace t ∧ PeerReplay p s base s trace t)

private theorem outcome_unchanged {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} {d : Decision}
    (ready : ∃ f tr, Completed base s f tr ∧ tr.length ≤ 250000 ∧ Frame p s f ∧ StackFrame p s f ∧
      f.regs.get? .x10 = some (decisionPointer p s d) ∧ f.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr f i = savedGpr s i) ∧
      (FitsTraceEvidence → SafeReplay p s base s tr f ∧ PeerReplay p s base s tr f))
    (memory : ∀ f, StackFrame p s f → decisionMemory p s f enr d) : Outcome p s base enr d := by
  obtain ⟨f,trace,run,length,frame,unchanged,value,stack,regs,cert⟩ := ready
  exact ⟨f,trace,run,length,frame,stack,regs,value,memory _ unchanged,cert⟩

theorem selected_free_decision (p : Placement) (s : Machine) (bucket : Address)
    (ep : Discv5.ENREndpoint.Endpoint) :
    selectFree (tableView p s) bucket ep =
      match (selectedFree p s bucket).1 with
      | .none => .omit
      | .some i => .install i ((selectedFree p s bucket).2.setWidth 8) (bucket.setWidth 8) ep := by
  unfold selectFree selectedFree countValue
  dsimp only
  split
  · rfl
  · rfl

private theorem finish_new {p : Placement} {s t : Machine} {base bucket : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t)
    (head : ∃ trace, Replay base (continuation s) s trace t ∧ trace.length ≤ 229385 ∧
      (FitsTraceEvidence → SafeReplay p s base s trace t ∧ PeerReplay p s base s trace t))
    (loc : t.regs.get? .PC = some (base + 148#64)) (label : t.regs.get? .x20 = some bucket)
    (platform : ∀ v, Frame p s v → v.regs.get? .x10 = some (scratchBase s) → CountEnvironment p v base) :
    Outcome p s base enr (selectFree (tableView p s) bucket (EndpointResult p s).2) := by
  obtain ⟨_,before,headLen,headCert⟩ := head
  obtain ⟨u,_,route,routeLen,state,atSelect,addr,mark,label,routeCert,_⟩ := selected_free_replay entry ready loc label platform
  obtain ⟨v,_,next,branchLen,frame,atBranch,same,x10,x19,x21,present,kept,stepCert,_⟩ :=
    omit_or_clear entry state.frame state.stack atSelect addr mark
  have post := state.preserve frame same (present state.present)
    (fun r h => kept r (by rcases h with rfl | rfl | rfl | rfl <;> simp))
  rw [selected_free_decision]
  cases chosen : (selectedFree p s bucket).1 with
  | none =>
    rw [chosen] at atBranch
    exact outcome_unchanged (prepared_return entry frame ⟨_,before.append (route.append next),by simp only [List.length_append,branchLen]; omega,fun evidence =>
        ⟨(headCert evidence).1.append (routeCert.1.append stepCert.1),
          (headCert evidence).2.append (routeCert.2.append stepCert.2)⟩⟩
      post.stackOnly post.saved (by simpa [resultAddress] using atBranch) post.stack x10) (fun _ bound => bound)
  | some i =>
    have decision : selectFree (tableView p s) bucket (EndpointResult p s).2 =
        .install i ((selectedFree p s bucket).2.setWidth 8) (bucket.setWidth 8) (EndpointResult p s).2 := by
      rw [selected_free_decision,chosen]
    have fit : i < 442 := Discv5.NodeAdd.selected_in_range decision
    obtain ⟨_,_,nonzero,_⟩ := slot_region entry fit
    rw [chosen] at atBranch x19
    change v.regs.get? .PC = some (if slotAddress (tableView p s) i = 0#64
      then base + 324#64 else base + 198#64) at atBranch
    rw [if_neg nonzero] at atBranch
    obtain ⟨f,_,final,finalLen,fFrame,ret,value,sp,saved,bytes,timer,stable,writeCert,_⟩ :=
      install_write_return entry post fit atBranch x19 x21 ((kept .x20 (by simp)).trans label)
    exact ⟨f,_,⟨before.append (route.append (next.append final)),ret⟩,by simp only [List.length_append,branchLen]; omega,fFrame,sp,saved,value,⟨bytes,timer,stable⟩,fun evidence =>
      ⟨(headCert evidence).1.append (routeCert.1.append (stepCert.1.append writeCert.1)),
        (headCert evidence).2.append (routeCert.2.append (stepCert.2.append writeCert.2))⟩⟩

theorem functional_replay {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (fitsPlatform : FitsPlatform p s base)
    (countPlatform : ∀ v, Frame p s v → v.regs.get? .x10 = some (scratchBase s) → CountEnvironment p v base) :
    Outcome p s base enr (reference (tableView p s) (decodedRecord p s enr)) := by
  have projection : udpProjection (decodedRecord p s enr).enr = .ok (EndpointResult p s) := reference_projection entry
  unfold reference
  rw [projection]
  dsimp only
  by_cases reject : (EndpointResult p s).1 = 0 ∨ (tableView p s).localId = (decodedRecord p s enr).id
  · rw [if_pos reject]
    exact outcome_unchanged (no_endpoint_or_self_return entry reject) (fun _ bound => bound)
  rw [if_neg reject]
  have accepted := fun h => reject (.inl h)
  have notLocal := fun h => reject (.inr h)
  rw [← show selectedSlot p s enr =
    Discv5.NodeFind.reference (fun i => ((tableView p s).slots i).findView) (idBytes (decodedRecord p s enr).id) from rfl]
  cases found : selectedSlot p s enr with
  | none =>
    obtain ⟨a,_,head,headLen,ready,loc,headCert⟩ := route_absent entry accepted notLocal found
    obtain ⟨b,_,next,nextLen,state,atBranch,bucket,result,fitsCert,_⟩ := route_new_fits entry ready accepted loc fitsPlatform
    let permit := fits (tableView p s) (EndpointResult p s).2 (bucketValue p s enr) 0
    change Outcome p s base enr (if permit then selectFree _ (bucketValue p s enr) _ else .omit)
    change b.regs.get? .PC = some (if permit then base + 148#64 else base + 324#64) at atBranch
    cases authorized : permit
    · have loc : b.regs.get? .PC = some (base + 324#64) := by simpa only [authorized,Bool.false_eq_true,if_false] using atBranch
      exact outcome_unchanged (prepared_return entry state.frame ⟨_,head.append next,by rw [List.length_append]; omega,fun evidence =>
          ⟨headCert.1.append (fitsCert evidence).1,headCert.2.append (fitsCert evidence).2⟩⟩ state.stackOnly state.saved
        loc state.stack (result authorized)) (fun _ bound => bound)
    · have loc : b.regs.get? .PC = some (base + 148#64) := by simpa only [authorized,if_true] using atBranch
      exact finish_new entry state ⟨_,head.append next,by rw [List.length_append]; omega,fun evidence =>
          ⟨headCert.1.append (fitsCert evidence).1,headCert.2.append (fitsCert evidence).2⟩⟩ loc bucket countPlatform
  | some i =>
    let ep := (EndpointResult p s).2
    let slot := slotAddress (tableView p s) i
    let permit := fits (tableView p s) ep (((tableView p s).slots i).bucket.zeroExtend 64) slot
    by_cases ahead : ((tableView p s).slots i).sequence.toNat < enr.seq.toNat
    · obtain ⟨a,_,head,headLen,ready,loc,chosen,headCert⟩ := route_present entry accepted notLocal found ahead
      have row := selected_slot_bound found
      obtain ⟨b,_,next,nextLen,state,atBranch,value,slotReg,fitsCert⟩ :=
        route_known_fits entry ready accepted row loc chosen fitsPlatform
      change Outcome p s base enr (if decide (((tableView p s).slots i).sequence.toNat < enr.seq.toNat) &&
        permit then .refresh i ep else .retain i)
      simp only [decide_eq_true ahead,Bool.true_and]
      have location : b.regs.get? .PC = some (if permit then base + 248#64 else base + 324#64) := atBranch
      cases authorized : permit
      · rw [authorized] at location
        exact outcome_unchanged (prepared_return entry state.frame ⟨_,head.append next,by rw [List.length_append]; omega,fun evidence =>
          ⟨headCert.1.append (fitsCert evidence).1,headCert.2.append (fitsCert evidence).2⟩⟩ state.stackOnly state.saved
          location state.stack value) (fun _ bound => bound)
      · rw [authorized] at location
        obtain ⟨f,_,tail,tailLen,frame,ret,result,sp,saved,bytes,timer,outside,writeCert,_⟩ :=
          refresh_write_return entry state row location slotReg
        exact ⟨f,_,⟨head.append (next.append tail),ret⟩,by simp only [List.length_append]; omega,frame,sp,saved,result,⟨bytes,timer,outside⟩,fun evidence =>
          ⟨headCert.1.append ((fitsCert evidence).1.append writeCert.1),
            headCert.2.append ((fitsCert evidence).2.append writeCert.2)⟩⟩
    · change Outcome p s base enr (if decide (((tableView p s).slots i).sequence.toNat < enr.seq.toNat) &&
        permit then .refresh i ep else .retain i)
      simp only [decide_eq_false ahead,Bool.false_and,Bool.false_eq_true,if_false]
      exact outcome_unchanged (stale_return entry accepted notLocal found (by omega)) (fun _ bound => bound)

end Discv5.NodeAdd.RISCV64
