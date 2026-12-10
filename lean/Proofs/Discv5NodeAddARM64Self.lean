import Proofs.Discv5NodeAddARM64EqualCall
import Proofs.Discv5NodeAddARM64Identifiers
import Proofs.Discv5ByteEqualARM64Replay

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.LogDistance.ARM64 (readNodeId)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.EntrySet.ARM64 (piece piece_valid within_piece)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)

set_option maxRecDepth 9500
set_option maxHeartbeats 2100000

theorem equal_entry {s u : State} (entry : Entry s enr) (phase : EndpointPhase s u enr) :
    Discv5.Requirements.ByteEqual.ARM64.Entry (equalLinked s u) := by
  let v := equalLinked s u
  have frame : StackFrame s v.mem := phase.frame
  have localValid := entry.readValid (stateHeader s) (by simp [readRegions])
  have remoteValid := entry.readValid (enrInput s) (by simp [readRegions])
  have text : childCode s .equal ∈ codeRegions s := by simp [codeRegions]
  have ret : Discv5.Requirements.ByteEqual.ARM64.returnPC v = sitePC s.pc 19 := site_edge _ 18 19 4#64 (by decide)
  refine ⟨frame.equalImage entry,entry.textValid _ text,phase.cursor.running,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact piece_valid _ localValid (by change 72+32≤2096; decide) (by change 72<2096; decide)
  · change (enrBase s).toNat+32≤2^64
    change (enrBase s).toNat+128≤2^64 at remoteValid
    omega
  · intro j fit
    change j<32 at fit
    change v.mem.canRead ((stateHeader s).base+72#64+BitVec.ofNat 64 j) 1 = true
    rw [BitVec.add_assoc,show 72#64 = BitVec.ofNat 64 72 from rfl,← BitVec.ofNat_add]
    exact frame.loanRead entry (r:=stateHeader s) (by simp [readRegions]) (prefix_not_stack s) (72+j) 1
      (by change 72+j+1≤2096; omega)
  · intro j fit
    change j<32 at fit
    exact frame.loanRead entry (r:=enrInput s) (by simp [readRegions]) (enr_not_stack s) j 1
      (by change j+1≤128; omega)
  · change u.sp.toNat%16=0
    rw [phase.sp]
    exact local_aligned entry
  · rw [ret]
    exact (entry.ownImage 19).1
  · rw [ret,frame.exec]
    exact (entry.ownImage 19).2.1
  · intro site invalid
    apply child_before_wrapper entry .equal 19
    rw [← ret,invalid]
    exact offset_in (entry.textValid _ text) (by change 4*site.val<44; have := site.isLt; omega)

structure SelfPhase (initial t : State) (enr : EthLib.Networking.Enr.Enr) : Prop where
  cursor : Cursor initial 19 t
  sp : t.sp = privateSP initial
  frame : StackFrame initial t.mem
  saved : SavedFrame initial t.mem
  result : t.readReg64 .x0 = if (view initial).localId = readNodeId t.mem (enrBase initial) then 1 else 0
  identityStable : readNodeId t.mem (enrBase initial) = readNodeId initial.mem (enrBase initial)
  endpoint : Discv5.ENREndpoint.ARM64.readEndpoint t.mem (endpointBase initial) =
    (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields initial.mem (enrBase initial))).2
  header : t.readReg64 (.gpr 28) = scratchBase initial
  enrPointer : t.readReg64 (.gpr 19) = enrBase initial
  recordPointer : t.readReg64 (.gpr 20) = recordBase initial
  endpointAvailable : (Discv5.ENREndpoint.reference
    (Discv5.ENREndpoint.ARM64.fields initial.mem (enrBase initial))).1 ≠ 0#64
  endpointRead : t.mem.canRead (endpointBase initial) 32 = true
  lowerStack : ∀ a, (Region.mk (stack initial).base 96).Contains a → t.mem.cells a = initial.mem.cells a

def equalEvents (s : State) : List Event :=
  [marked s 13,.caller ⟨sitePC s.pc 14,some (scratchBase s+8#64,8),none⟩,
    marked s 15,marked s 16,marked s 17,marked s 18]

theorem compare_local_bounded_recorded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (ep : EndpointPhase s u enr) (available : u.readReg64 .x0 ≠ 0#64) :
    ∃ (t : State) (events : List (Observation .equal)),
      Replay s.pc (continuation s) u (equalEvents s ++ events.map (Event.child .equal)) t ∧
      SelfPhase s t enr ∧ events.length ≤ 229 ∧
      Discv5.Requirements.ByteEqual.ARM64.Completed (equalLinked s u) t events := by
  let v := equalLinked s u
  have before := equal_setup entry ep available
  have ready := equal_entry entry ep
  obtain ⟨⟨t,events,done,_,bound⟩,_⟩ := children.equal.termination v ready
  have called : Replay s.pc (continuation s) v (events.map (Event.child .equal)) t := by
    simpa only [List.append_nil] using
      (Replay.child (base:=s.pc) (stop:=continuation s) 18 rfl rfl rfl ready done (.done t))
  have traceBound : events.length ≤ 229 := by
    change events.length = 7 * (v.readReg64 .x2).toNat + 5 at bound
    change events.length = 229 at bound
    omega
  have abi := children.equal.abi v t events ready done
  have mem : t.mem = u.mem := abi.2.1.memory
  have running : t.status = .Running := abi.2.1.status.trans ep.cursor.running
  have frame : StackFrame s t.mem := mem.symm ▸ ep.frame
  have saved : SavedFrame s t.mem := mem.symm ▸ ep.saved
  have pc : t.pc = sitePC s.pc 19 := abi.1.trans (site_edge _ 18 19 4#64 (by decide))
  have left (i : Nat) (fit : i<32) :
      v.mem.read8 (stateBase s+72#64+BitVec.ofNat 64 i) = s.mem.read8 (stateBase s+72#64+BitVec.ofNat 64 i) := by
    have compared : StackFrame s v.mem := ep.frame
    have valid := entry.readValid (stateHeader s) (by simp [readRegions])
    have hit : (stateHeader s).Contains (stateBase s+72#64+BitVec.ofNat 64 i) :=
      within_piece (stateHeader s) valid (off:=72) (width:=32) (by change 72+32≤2096; decide) ⟨i,fit,rfl⟩
    unfold Memory.read8
    rw [compared.regionCells entry (by simp [readRegions]) (prefix_not_stack s) hit]
  have right (i : Nat) (fit : i<32) :
      v.mem.read8 (enrBase s+BitVec.ofNat 64 i) = s.mem.read8 (enrBase s+BitVec.ofNat 64 i) := by
    have compared : StackFrame s v.mem := ep.frame
    have valid := entry.readValid (enrInput s) (by simp [readRegions])
    have hit := offset_in valid (by change i<128; omega)
    have cells := compared.regionCells entry (by simp [readRegions]) (enr_not_stack s) hit
    change v.mem.cells (enrBase s+BitVec.ofNat 64 i) = s.mem.cells (enrBase s+BitVec.ofNat 64 i) at cells
    unfold Memory.read8
    rw [cells]
  have remote : readNodeId t.mem (enrBase s) = readNodeId s.mem (enrBase s) := by
    rw [mem]
    apply bytes_id_injective
    intro i fit
    rw [node_id_at _ _ fit,node_id_at _ _ fit]
    exact right i fit
  have classifier := children.equal.reference v t events ready done
  have established : t.readReg64 .x0 = if (view s).localId=readNodeId t.mem (enrBase s) then 1 else 0 := by
    rw [remote]
    change t.readReg64 .x0 = Discv5.Reference.byteEqual
      (fun i => v.mem.read8 (stateBase s+72#64+BitVec.ofNat 64 i))
      (fun i => v.mem.read8 (enrBase s+BitVec.ofNat 64 i)) 32 at classifier
    rw [classifier]
    by_cases idMatch : (view s).localId = readNodeId s.mem (enrBase s)
    · rw [if_pos idMatch]
      exact (Discv5.Reference.byteEqual_eq_one_iff _ _ _).mpr ((self_id left right).mpr idMatch)
    · rw [if_neg idMatch]
      unfold Discv5.Reference.byteEqual
      have neg : ¬ (List.range 32).all (fun i =>
          v.mem.read8 (stateBase s+72#64+BitVec.ofNat 64 i) == v.mem.read8 (enrBase s+BitVec.ofNat 64 i)) = true := by
        intro all
        apply idMatch
        apply (self_id left right).mp
        intro i fit
        exact beq_iff_eq.mp (List.all_eq_true.mp all i (List.mem_range.mpr fit))
      rw [if_neg neg]
  have endpoint : Discv5.ENREndpoint.ARM64.readEndpoint t.mem (endpointBase s) =
      (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).2 := by
    obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
    have compared := ep.typed.symm.trans (udp_projection_eq layout)
    rw [mem]
    exact congrArg Prod.snd (Except.ok.inj compared)
  have portAvailable : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64 := by
    obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
    have compared := ep.typed.symm.trans (udp_projection_eq layout)
    exact (congrArg Prod.fst (Except.ok.inj compared)) ▸ available
  have keep (r : BitVec 5) (nonvolatile : 19≤r.toNat) : t.readReg64 (.gpr r) = v.readReg64 (.gpr r) := by
    have notSmall (j : BitVec 5) (small : j.toNat≤5) : r≠j := fun h => by rw [h] at nonvolatile; omega
    have reg := abi.2.1.registers r (notSmall 0 (by decide)) (notSmall 1 (by decide))
      (notSmall 2 (by decide)) (notSmall 3 (by decide)) (notSmall 4 (by decide)) (notSmall 5 (by decide))
    simp only [State.readReg64,RegFile.read] at reg ⊢
    rw [reg]
  exact ⟨t,events,before.append called,⟨⟨frame.loaded entry,running,pc⟩,abi.2.2.trans ep.sp,
    frame,saved,established,remote,endpoint,(keep 28 (by decide)).trans ep.header,
    (keep 19 (by decide)).trans ep.enrPointer,(keep 20 (by decide)).trans ep.recordPointer,portAvailable,mem.symm ▸ ep.endpointRead,mem.symm ▸ ep.lowerStack⟩,traceBound,done⟩

/-- Projection retaining the established bounded comparison interface. -/
theorem compare_local_bounded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (ep : EndpointPhase s u enr) (available : u.readReg64 .x0 ≠ 0#64) :
    ∃ (t : State) (events : List (Observation .equal)),
      Replay s.pc (continuation s) u (equalEvents s ++ events.map (Event.child .equal)) t ∧
      SelfPhase s t enr ∧ events.length ≤ 229 := by
  obtain ⟨t,events,run,phase,bound,_⟩ := compare_local_bounded_recorded entry children ep available
  exact ⟨t,events,run,phase,bound⟩

/-- Projection retaining the local-node comparison interface. -/
theorem compare_local {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (ep : EndpointPhase s u enr) (available : u.readReg64 .x0 ≠ 0#64) :
    ∃ (t : State) (events : List (Observation .equal)),
      Replay s.pc (continuation s) u (equalEvents s ++ events.map (Event.child .equal)) t ∧
      SelfPhase s t enr := by
  obtain ⟨t,events,run,phase,_⟩ := compare_local_bounded entry children ep available
  exact ⟨t,events,run,phase⟩

end Discv5.NodeAdd.ARM64
