import Proofs.Discv5NodeAddARM64Bucket

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.EntrySet.ARM64 (piece read_piece)

set_option maxHeartbeats 2300000

theorem StackFrame.fitsImage {s : State} {m : Memory} (frame : StackFrame s m)
    (entry : Entry s enr) : Discv5.IPFits.ARM64.ImageLoaded (childPC s.pc .fits) m := by
  intro i
  obtain ⟨aligned,exec,word⟩ := entry.fitsImage i
  refine ⟨aligned,(frame.exec _ _).trans exec,?_⟩
  exact (frame.childWord entry .fits (by simp [codeRegions])
    (by change 4*i.val+4≤292; have := i.isLt; omega)).trans word

theorem StackFrame.lanImage {s : State} {m : Memory} (frame : StackFrame s m)
    (entry : Entry s enr) : Discv5.IPLAN.ARM64.ImageLoaded (lanCode s).base m := by
  intro i
  obtain ⟨aligned,exec,word⟩ := entry.lanImage i
  refine ⟨aligned,(frame.exec _ _).trans exec,?_⟩
  exact (frame.textWord entry (r:=lanCode s) (by simp [codeRegions])
    (by intro eq; have := congrArg Region.size eq; change 212=224 at this; omega)
    (by change 4*i.val+4≤212; have := i.isLt; omega)).trans word

theorem StackFrame.prefixImage {s : State} {m : Memory} (frame : StackFrame s m)
    (entry : Entry s enr) : Discv5.Model.PrefixEqual.ARM64.ImageLoaded (prefixCode s).base m := by
  intro i hi
  obtain ⟨aligned,exec,word⟩ := entry.prefixImage i hi
  refine ⟨aligned,(frame.exec _ _).trans exec,?_⟩
  exact (frame.textWord entry (r:=prefixCode s) (by simp [codeRegions])
    (by intro eq; have := congrArg Region.size eq; change 80=224 at this; omega)
    (by change 4*i+4≤80; change i<20 at hi; omega)).trans word

structure FitsSetup (s v : State) (enr : EthLib.Networking.Enr.Enr) (site : Site) : Prop where
  running : v.status = .Running
  pc : v.pc = childPC s.pc .fits
  link : v.readReg64 .lr = sitePC s.pc site
  sp : v.sp = privateSP s
  context : v.readReg64 .x0 = scratchBase s
  candidate : v.readReg64 .x1 = endpointBase s
  frame : StackFrame s v.mem
  endpoint : Discv5.ENREndpoint.ARM64.readEndpoint v.mem (endpointBase s) =
    (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).2
  endpointAvailable : (Discv5.ENREndpoint.reference
    (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64
  endpointRead : v.mem.canRead (endpointBase s) 32 = true
  lowerRead : ∀ j < 96, v.mem.canRead ((stack s).base+BitVec.ofNat 64 j) 1 = true

theorem fits_stateBase {s v : State} {site : Site} (entry : Entry s enr) (setup : FitsSetup s v enr site) :
    Discv5.IPFits.ARM64.stateBase v = stateBase s := by
  unfold Discv5.IPFits.ARM64.stateBase Discv5.IPFits.ARM64.context
  rw [setup.context]
  exact setup.frame.statePointer entry

theorem fits_policy {s v : State} {site : Site} (entry : Entry s enr) (setup : FitsSetup s v enr site) :
    Discv5.IPFits.ARM64.policy v = (view s).policy := by
  have word (off : Nat) (fit : off+8≤2096) :
      v.mem.read64 (stateBase s+BitVec.ofNat 64 off) =
        s.mem.read64 (stateBase s+BitVec.ofNat 64 off) :=
    setup.frame.loanWord entry (r:=stateHeader s) (by simp [readRegions]) (prefix_not_stack s)
      off (by exact fit)
  change Discv5.IPFits.ARM64.policy v = Discv5.IPFits.ARM64.policy s
  unfold Discv5.IPFits.ARM64.policy
  rw [fits_stateBase entry setup]
  change (⟨v.mem.read64 (stateBase s+BitVec.ofNat 64 2064),v.mem.read64 (stateBase s+BitVec.ofNat 64 2056),
    v.mem.read64 (stateBase s+BitVec.ofNat 64 2072),v.mem.read64 (stateBase s+BitVec.ofNat 64 2080),
    v.mem.read64 (stateBase s+BitVec.ofNat 64 2088) != 0⟩ : Discv5.IPFits.Policy) = _
  rw [word 2064 (by decide),word 2056 (by decide),word 2072 (by decide),word 2080 (by decide),word 2088 (by decide)]
  rfl

theorem fits_family {s v : State} {site : Site} (setup : FitsSetup s v enr site) :
    (Discv5.IPFits.ARM64.endpoint v.mem (Discv5.IPFits.ARM64.candidateBase v)).family = 4 ∨
    (Discv5.IPFits.ARM64.endpoint v.mem (Discv5.IPFits.ARM64.candidateBase v)).family = 6 := by
  have same := congrArg Discv5.ENREndpoint.Endpoint.family setup.endpoint
  change v.mem.read64 (endpointBase s+8#64) = _ at same
  change v.mem.read64 (v.readReg64 .x1+8#64)=4 ∨ v.mem.read64 (v.readReg64 .x1+8#64)=6
  rw [setup.candidate,same]
  have live := setup.endpointAvailable
  let r := Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s)
  change (Discv5.ENREndpoint.reference r).1 ≠ 0#64 at live
  change (Discv5.ENREndpoint.reference r).2.family = 4 ∨ (Discv5.ENREndpoint.reference r).2.family = 6
  cases h4 : Discv5.ENREndpoint.accepts4 r <;> cases h6 : Discv5.ENREndpoint.accepts6 r <;>
    simp [Discv5.ENREndpoint.reference,h4,h6] at live ⊢

theorem fits_entry {s v : State} {site : Site} (entry : Entry s enr) (setup : FitsSetup s v enr site) :
    Discv5.IPFits.ARM64.Entry v := by
  have sb := fits_stateBase entry setup
  have p := fits_policy entry setup
  have family := fits_family setup
  have sp : Discv5.IPFits.ARM64.stack v = ⟨(stack s).base,96⟩ := by
    unfold Discv5.IPFits.ARM64.stack
    rw [child_stack_base setup.sp]
  have ret : Discv5.IPFits.ARM64.returnPC v = sitePC s.pc site := setup.link
  have localCode : Discv5.IPFits.ARM64.callerCode v = childCode s .fits := by
    unfold Discv5.IPFits.ARM64.callerCode childCode
    rw [setup.pc]
    rfl
  have lan : Discv5.IPFits.ARM64.lanCode v = lanCode s := by
    unfold Discv5.IPFits.ARM64.lanCode lanCode
    rw [setup.pc]
  have prefixEq : Discv5.IPFits.ARM64.prefixCode v = prefixCode s := by
    unfold Discv5.IPFits.ARM64.prefixCode prefixCode
    rw [setup.pc]
  have tab : Discv5.IPFits.ARM64.tableLoan v = tableLoan s := by
    unfold Discv5.IPFits.ARM64.tableLoan Discv5.IPFits.ARM64.tableBase
    rw [sb]
    rfl
  have scratchValid := entry.readValid (scratch s) (by simp [readRegions])
  have stateValid := entry.readValid (stateHeader s) (by simp [readRegions])
  have candidate : Discv5.IPFits.ARM64.candidateBase v = endpointBase s := setup.candidate
  have endpointEnt := endpoint_spill_valid entry
  have lower := entry.below
  have ownBase : (childPC s.pc .fits).toNat = s.pc.toNat-304 := by
    unfold childPC
    exact BitVec.toNat_sub_of_le (by change 304≤s.pc.toNat; omega)
  have whole : s.pc.toNat+444≤2^64 := entry.textValid (callerCode s) (by simp [codeRegions])
  have atSite : (sitePC s.pc site).toNat = s.pc.toNat+4*site.val := by
    have bound := site.isLt
    unfold sitePC
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 4*site.val < 2^64),
      Nat.mod_eq_of_lt (by omega : s.pc.toNat+4*site.val < 2^64)]
  refine {
    running := setup.running
    callerImage := setup.pc.symm ▸ setup.frame.fitsImage entry
    lanImage := ?_
    prefixImage := ?_
    codeBelow := ?_
    callerValid := localCode.symm ▸ entry.textValid _ (by simp [codeRegions])
    contextValid := ?_
    candidateValid := candidate.symm ▸ endpointEnt
    tableValid := ?_
    candidateFamily := family
    prefixFits := ?_
    contextRead := ?_
    candidateRead := ?_
    policyRead := ?_
    tableRead := ?_
    stackLower := ?_
    stackAligned := setup.sp.symm ▸ local_aligned entry
    stackRead := sp.symm ▸ setup.lowerRead
    stackWrite := sp.symm ▸ setup.frame.lowerWritable entry
    separateFrame := ?_
    returnOutside := ?_
    returnAligned := ret.symm ▸ (entry.ownImage site).1
    returnExecutable := ?_
  }
  · rw [setup.pc]
    exact setup.frame.lanImage entry
  · rw [setup.pc]
    exact setup.frame.prefixImage entry
  · rw [setup.pc,ownBase]
    omega
  · rw [setup.context]
    change (scratchBase s).toNat+32≤2^64 at scratchValid
    omega
  · rw [sb]
    exact entry.tableExtent
  · rw [p]
    unfold Discv5.IPFits.Policy.prefix
    split
    · have h := entry.prefix4
      omega
    · exact entry.prefix6
  · unfold Discv5.IPFits.ARM64.context
    rw [setup.context]
    exact setup.frame.loanRead entry (r:=scratch s) (by simp [readRegions]) (scratch_not_stack s)
      8 8 (by change 8+8≤32; decide)
  · intro i h
    change v.mem.canRead (Discv5.IPFits.ARM64.candidateBase v+8#64+BitVec.ofNat 64 i) 1 = true
    change i<24 at h
    rw [candidate,BitVec.add_assoc,show 8#64=BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
    exact read_piece v.mem (endpointSpill s) (off:=8+i) (width:=1)
      (by change 8+i+1≤32; omega) setup.endpointRead
  · intro i h
    change v.mem.canRead (Discv5.IPFits.ARM64.stateBase v+2056#64+BitVec.ofNat 64 i) 1 = true
    change i<40 at h
    rw [sb,BitVec.add_assoc,show 2056#64=BitVec.ofNat 64 2056 from rfl,← BitVec.ofNat_add]
    exact setup.frame.loanRead entry (r:=stateHeader s) (by simp [readRegions]) (prefix_not_stack s)
      (2056+i) 1 (by change 2056+i+1≤2096; omega)
  · rw [tab]
    intro i bound
    exact setup.frame.loanRead entry (r:=tableLoan s) (by simp [readRegions]) (table_not_stack s)
      i 1 (by change i<442*448 at bound; change i+1≤442*448; omega)
  · rw [setup.sp,privateSP,BitVec.toNat_sub_of_le (by have := entry.stackLower; change 128≤s.sp.toNat; omega)]
    change 96≤s.sp.toNat-128
    have := entry.stackLower
    omega
  · rw [sp,localCode,lan,prefixEq,tab]
    intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact child_stack_disjoint entry _ (by simp [codeRegions])
        (by intro eq; have := congrArg Region.size eq; change 292=224 at this; omega)
    · exact child_stack_disjoint entry _ (by simp [codeRegions])
        (by intro eq; have := congrArg Region.size eq; change 212=224 at this; omega)
    · exact child_stack_disjoint entry _ (by simp [codeRegions])
        (by intro eq; have := congrArg Region.size eq; change 80=224 at this; omega)
    · intro a inner lowerStack
      apply child_stack_disjoint entry (scratch s) (by simp [readRegions]) (scratch_not_stack s) a _ lowerStack
      change (v.readReg64 .x0+8#64).toNat≤a.toNat ∧ a.toNat<(v.readReg64 .x0+8#64).toNat+8 at inner
      rw [setup.context,BitVec.toNat_add,show (8#64).toNat=8 from rfl,
        Nat.mod_eq_of_lt (by change (scratchBase s).toNat+32≤2^64 at scratchValid; omega)] at inner
      change (scratchBase s).toNat≤a.toNat ∧ a.toNat<(scratchBase s).toNat+32
      omega
    · intro a inner lowerStack
      apply child_frame_outside_endpoint entry lowerStack
      change (Discv5.IPFits.ARM64.candidateBase v+8#64).toNat≤a.toNat ∧
        a.toNat<(Discv5.IPFits.ARM64.candidateBase v+8#64).toNat+24 at inner
      rw [candidate,BitVec.toNat_add,show (8#64).toNat=8 from rfl,
        Nat.mod_eq_of_lt (by change (endpointBase s).toNat+32≤2^64 at endpointEnt; omega)] at inner
      change (endpointBase s).toNat≤a.toNat ∧ a.toNat<(endpointBase s).toNat+32
      omega
    · intro a inner lowerStack
      apply child_stack_disjoint entry (stateHeader s) (by simp [readRegions]) (prefix_not_stack s) a _ lowerStack
      change (Discv5.IPFits.ARM64.stateBase v+2056#64).toNat≤a.toNat ∧
        a.toNat<(Discv5.IPFits.ARM64.stateBase v+2056#64).toNat+40 at inner
      rw [sb,BitVec.toNat_add,show (2056#64).toNat=2056 from rfl,
        Nat.mod_eq_of_lt (by change (stateBase s).toNat+2096≤2^64 at stateValid; omega)] at inner
      change (stateBase s).toNat≤a.toNat ∧ a.toNat<(stateBase s).toNat+2096
      omega
    · exact child_stack_disjoint entry _ (by simp [readRegions]) (table_not_stack s)
  · rw [localCode,lan,prefixEq,ret]
    intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact child_before_wrapper entry _ _
    · intro inside
      change _ ∧ (sitePC s.pc site).toNat<
        ((childPC s.pc .fits)-304#64).toNat+212 at inside
      rw [atSite,BitVec.toNat_sub_of_le (by change 304≤(childPC s.pc .fits).toNat; rw [ownBase]; omega),ownBase] at inside
      omega
    · intro inside
      change _ ∧ (sitePC s.pc site).toNat<
        ((childPC s.pc .fits)-80#64).toNat+80 at inside
      rw [atSite,BitVec.toNat_sub_of_le (by change 80≤(childPC s.pc .fits).toNat; rw [ownBase]; omega),ownBase] at inside
      omega
  · rw [ret,setup.frame.exec]
    exact (entry.ownImage site).2.1

end Discv5.NodeAdd.ARM64
