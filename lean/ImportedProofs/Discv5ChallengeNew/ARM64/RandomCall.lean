import ImportedProofs.Discv5ChallengeNew.ARM64.Readable

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region CallAccess)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

set_option maxRecDepth 13000

def childStack (s : State) : Region := regionSlice (stackBytes s) 0 608

structure RandomCall (s v : State) (off resume : Nat) : Prop where
  pc : v.pc = randomBase s.pc
  link : v.readReg64 .lr = site s.pc resume
  live : v.status = .Running
  sp : v.sp = s.sp - 96#64
  mem : Frame s v.mem
  reads : ReadsKept s.mem v.mem
  stateArg : v.readReg64 .x0 = root s
  outputArg : v.readReg64 .x1 = (regionSlice (slotLoan s) off 16).base
  sizeArg : v.readReg64 .x2 = 16#64

theorem RandomCall.randomStack {s v : State} {off ret} (call : RandomCall s v off ret) :
    (Random.ARM64.callerStackRegion v) = childStack s := by
  change (⟨v.sp - 608#64, 608⟩ : Region) = ⟨s.sp - 704#64 + 0#64, 608⟩
  rw [call.sp]
  apply congrArg (fun p => (⟨p, 608⟩ : Region))
  bv_omega

theorem RandomCall.randomCounter {s v : State} {off ret} (call : RandomCall s v off ret) :
    Random.ARM64.callerCounterRegion v = counterBytes s := by
  unfold Random.ARM64.callerCounterRegion counterBytes counterAddress
  rw [call.stateArg]

theorem RandomCall.randomKey {s v : State} {off ret} (call : RandomCall s v off ret) :
    Random.ARM64.callerKeyRegion v = keyBytes s := by
  unfold Random.ARM64.callerKeyRegion keyBytes keyAddress
  rw [call.stateArg]

theorem RandomCall.randomOutput {s v : State} {off ret} (call : RandomCall s v off ret) :
    Random.ARM64.callerOutputRegion v = regionSlice (slotLoan s) off 16 := by
  unfold Random.ARM64.callerOutputRegion
  rw [call.outputArg, call.sizeArg]
  rfl

theorem child_stack_inside {s : State} {sha calls} (entry : Entry s sha calls)
    {p : Word} (h : (childStack s).Contains p) : (stackBytes s).Contains p :=
  regionSlice_inside (stackBytes s) 0 608 (stack_valid entry) (by change 0 + 608 ≤ 704; decide) p h

theorem random_exclusive {s v : State} {sha calls off ret p} (entry : Entry s sha calls)
    (call : RandomCall s v off ret) (fits : off + 16 ≤ 135)
    (h : (Random.ARM64.scope (randomBase s.pc) sha (copyBase s.pc) v).exclusive p) : Written s p := by
  change (Random.ARM64.callerStackRegion v).Contains p ∨
    (Random.ARM64.callerCounterRegion v).Contains p ∨ (Random.ARM64.callerOutputRegion v).Contains p at h
  rw [call.randomStack, call.randomCounter, call.randomOutput] at h
  rcases h with stack | counter | output
  · exact ⟨stackBytes s, by simp, child_stack_inside entry stack⟩
  · exact ⟨counterBytes s, by simp, counter⟩
  · exact slot_in_written entry fits output

theorem random_shared {s v : State} {sha off ret p} (call : RandomCall s v off ret)
    (h : (Random.ARM64.scope (randomBase s.pc) sha (copyBase s.pc) v).shared p) :
    (scope s sha).shared p := by
  change (Random.ARM64.callerKeyRegion v).Contains p ∨
    (Random.ARM64.wrapperImage (randomBase s.pc)).Contains p ∨
      (callerImage sha).Contains p ∨ (Random.ARM64.copyImage (copyBase s.pc)).Contains p at h
  rw [call.randomKey] at h
  rcases h with key | random | shaImage | copy
  · exact shared_data (by simp [dataRegions]) key
  · exact shared_code (by simp [codeRegions, Random.ARM64.wrapperImage]) random
  · exact shared_code (by simp [codeRegions]) shaImage
  · exact shared_code (by simp [codeRegions, Random.ARM64.copyImage]) copy

theorem random_entry {s v : State} {sha calls off ret} (entry : Entry s sha calls)
    (call : RandomCall s v off ret) (fits : off + 16 ≤ 135) :
    Random.ARM64.Entry (randomBase s.pc) sha (copyBase s.pc) calls v := by
  let out := regionSlice (slotLoan s) off 16
  have available := entry.frameAvailable
  have align := entry.stackAligned
  have below : 96 ≤ s.sp.toNat := by omega
  have stackAddr : v.sp.toNat = s.sp.toNat - 96 := by rw [call.sp, Discv5.Reseed.ARM64.stack_address s 96 below]
  have outFit : out.Valid := regionSlice_valid (slotLoan s) off 16 entry.slotValid
    (by change off + 16 ≤ 136; omega)
  have stackExt (p : Word) (h : (Random.ARM64.callerStackRegion v).Contains p) :
      (stackBytes s).Contains p := child_stack_inside entry (call.randomStack ▸ h)
  have outSlot (p : Word) (h : (Random.ARM64.callerOutputRegion v).Contains p) :
      (slotLoan s).Contains p :=
    regionSlice_inside (slotLoan s) off 16 entry.slotValid
      (by change off + 16 ≤ 136; omega) p (call.randomOutput ▸ h)
  refine {
    pc := call.pc, running := call.live, aligned := ?_, reserve := by rw [stackAddr]; omega
    rootValid := ?_, outputValid := call.randomOutput ▸ outFit
    ownValid := entry.codeValid _ (by simp [codeRegions, Random.ARM64.wrapperImage])
    shaValid := entry.codeValid _ (by simp [codeRegions])
    copyValid := entry.codeValid _ (by simp [codeRegions, Random.ARM64.copyImage])
    separate := fun p wh rh => entry.separated _ (written_in_exclusive (random_exclusive entry call fits wh))
      (random_shared call rh)
    stackCounter := ?_, stackOutput := ?_, counterOutput := ?_, wrapperCopy := ?_
    keyRead := ?_, counterRead := ?_, counterWrite := ?_, stackRead := ?_, stackWrite := ?_
    outputWrite := ?_, ownLoaded := ?_, shaLoaded := ?_, copyLoaded := call.mem.copyLoaded entry
    relocated := entry.relocations
  }
  · rw [stackAddr]
    omega
  · change (v.readReg64 .x0).toNat + 152 ≤ 2^64
    rw [call.stateArg]
    have := entry.stateExtent
    omega
  · intro p ⟨stk, count⟩
    exact entry.stackCounter p ⟨stackExt p stk, call.randomCounter ▸ count⟩
  · intro p ⟨stk, dst⟩
    exact entry.stackSlot p ⟨stackExt p stk, outSlot p dst⟩
  · intro p ⟨count, dst⟩
    exact entry.slotCounter p ⟨outSlot p dst, call.randomCounter ▸ count⟩
  · have edges := entry.codeSeparate
    unfold codeRegions at edges
    have apart := (List.pairwise_cons.mp (List.pairwise_cons.mp edges).2).1
      (Random.ARM64.wrapperImage (randomBase s.pc)) (by simp [Random.ARM64.wrapperImage])
    intro p ⟨a, b⟩
    exact apart p ⟨b, a⟩
  · intro p inside
    exact call.reads _ _ (entry.reads _ ⟨keyBytes s, by simp [dataRegions], call.randomKey ▸ inside⟩)
  · intro p inside
    exact call.reads _ _ (entry.reads _ ⟨counterBytes s, by simp, call.randomCounter ▸ inside⟩)
  · intro p inside
    rw [call.mem.write]
    exact entry.writes _ ⟨counterBytes s, by simp, call.randomCounter ▸ inside⟩
  · intro p inside
    exact call.reads _ _ (entry.reads _ ⟨stackBytes s, by simp, stackExt p inside⟩)
  · intro p inside
    rw [call.mem.write]
    exact entry.writes _ ⟨stackBytes s, by simp, stackExt p inside⟩
  · intro p inside
    rw [call.mem.write]
    exact entry.writes _ ⟨slotLoan s, by simp, outSlot p inside⟩
  · apply codeLoaded_of_cells entry.random
    intro i hi
    change i < 184 at hi
    have r := entry.codeValid (Random.ARM64.wrapperImage (randomBase s.pc))
      (by simp [Random.ARM64.wrapperImage, codeRegions])
    exact call.mem.keepsShared entry (shared_code (by simp [Random.ARM64.wrapperImage, codeRegions])
      (caller_region_contains_offset _ r i hi))
  · apply codeLoaded_of_cells entry.shaLoaded
    intro i hi
    change i < 896 at hi
    exact call.mem.keepsShared entry (shared_code (by simp [codeRegions]) (caller_region_contains_offset _
      (entry.codeValid (callerImage sha) (by simp [codeRegions])) i hi))

theorem random_advance {s v : State} {sha calls off ret} (entry : Entry s sha calls)
    (call : RandomCall s v off ret) (fits : off + 16 ≤ 135) :
    ∃ t obs,
      Random.ARM64.Completed (randomBase s.pc) sha (copyBase s.pc) calls v t obs ∧
      Random.ARM64.Trace (Random.ARM64.program (randomBase s.pc) calls) v obs t ∧
      t.pc = site s.pc ret ∧ t.status = .Running ∧ ModeledCPUABI v t ∧ Random.ARM64.Functional v t ∧
      Frame s t.mem ∧ ReadsKept v.mem t.mem ∧ GlobalTail t = GlobalTail v ∧
      (∀ e ∈ obs, CallAccess (scope s sha) (observedAccessEvent e)) ∧
      (∀ p, ¬(childStack s).Contains p → ¬(counterBytes s).Contains p →
        ¬(regionSlice (slotLoan s) off 16).Contains p → t.mem.cells p = v.mem.cells p) := by
  have ready := random_entry entry call fits
  let verified := _root_.ARM64.discv5_random.equal
  obtain ⟨t, obs, completed, live, _⟩ := verified.termination.1 _ _ _ _ _ ready
  have ⟨pc, abi⟩ := verified.abi _ _ _ _ _ _ _ ready completed
  have ⟨state, perms, permissions⟩ := verified.memorySafety _ _ _ _ _ _ _ ready completed
  have ⟨actual, platform⟩ := verified.effects _ _ _ _ _ _ _ ready completed
  have functional := verified.reference _ _ _ _ _ _ _ ready completed
  refine ⟨t, obs, completed, actual, pc.trans call.link, live, abi, functional, ?_,
    random_keeps_reads actual, platform, ?_, ?_⟩
  · apply call.mem.advance _ perms
    intro p outside
    have away : ¬(Random.ARM64.scope (randomBase s.pc) sha (copyBase s.pc) v).exclusive p :=
      fun h => outside (random_exclusive entry call fits h)
    exact state p (fun h => away (.inl h)) (fun h => away (.inr (.inl h))) (fun h => away (.inr (.inr h)))
  · intro event member
    have granted := permissions event member
    refine ⟨?_, fun p h => written_in_exclusive (random_exclusive entry call fits (granted.2.1 p h)),
      granted.2.2.1, granted.2.2.2⟩
    intro p used
    rcases granted.1 p used with shared | exclusive
    · exact .inl (random_shared call shared)
    · exact .inr (written_in_exclusive (random_exclusive entry call fits exclusive))
  · simpa only [call.randomStack, call.randomCounter, call.randomOutput] using state

end Discv5.ChallengeNew.ARM64
