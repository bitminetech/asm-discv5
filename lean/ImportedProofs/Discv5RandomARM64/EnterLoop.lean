import ImportedProofs.Discv5RandomARM64.Entry

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (Word stack_address writeWords_canRead writeWords_canWrite codeLoaded_through_cells)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

theorem caller_counter_valid {s : State} (valid : (⟨s.readReg64 .x0,152⟩ : Region).Valid) :
    (callerCounterRegion s).Valid := by
  change (s.readReg64 .x0).toNat + 152 ≤ 2^64 at valid
  change (s.readReg64 .x0 + 144#64).toNat + 8 ≤ 2^64
  rw [BitVec.toNat_add,show (144#64 : Word).toNat = 144 from rfl,Nat.mod_eq_of_lt (by omega)]
  omega

theorem loop_scratch (s : State) : scratch (loopStart s) = ⟨s.sp - 608#64,512⟩ := by
  unfold scratch
  rw [(loop_entry_registers s).stack,BitVec.sub_sub]
  rfl

theorem scratch_inside (s : State) {p : Word} (hit : (scratch (loopStart s)).Contains p) :
    (callerStackRegion s).Contains p := by
  rw [loop_scratch] at hit
  change (s.sp - 608#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 608#64).toNat + 512 at hit
  change (s.sp - 608#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 608#64).toNat + 608
  omega

theorem saved_outside_scratch {s : State} {p : Word} (reserve : 608 ≤ s.sp.toNat)
    (saved : (savedArea s).Contains p) : ¬ (scratch (loopStart s)).Contains p := by
  rw [loop_scratch]
  change (s.sp - 96#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 96#64).toNat + 96 at saved
  intro hit
  change (s.sp - 608#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 608#64).toNat + 512 at hit
  rw [stack_address s 96 (by omega)] at saved
  rw [stack_address s 608 reserve] at hit
  omega

theorem loop_entry_authority {base sha copy : Word} {calls : BranchWords} {s : State}
    (entry : Entry base sha copy calls s) : BodyAuthority base sha copy calls (loopStart s) := by
  let t := loopStart s
  have regs := loop_entry_registers s
  have reserve := entry.reserve
  have sp := regs.stack
  have aligned := entry.aligned
  have spNat : t.sp.toNat = s.sp.toNat - 192 := by
    rw [sp,stack_address s 192 (by omega)]
  have root : t.readReg64 .x19 = s.readReg64 .x0 := regs.root
  have dst : t.readReg64 .x20 = s.readReg64 .x1 := regs.destination
  have len : t.readReg64 .x21 = s.readReg64 .x2 := regs.length
  have counter : counterRegion t = callerCounterRegion s := by
    simp only [counterRegion,counterAddress,root,callerCounterRegion]
  have key : (⟨keyAddress t,32⟩ : Region) = callerKeyRegion s := by
    simp only [keyAddress,root,callerKeyRegion]
  have out : output t = callerOutputRegion s := by
    simp only [output,remaining,dst,len,callerOutputRegion]
  have read (p : Word) (r : s.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
    rw [regs.memory]
    exact writeWords_canRead _ _ _ _ _ _ r
  have write (p : Word) (r : s.mem.canWrite p 1 = true) : t.mem.canWrite p 1 = true := by
    rw [regs.memory,Discv5.Reseed.ARM64.frameMem,writeWords_canWrite]
    exact r
  have saved (p : Word) (h : (scope base sha copy s).shared p) : t.mem.cells p = s.mem.cells p := by
    rw [regs.memory]
    exact saved_outside s reserve p (fun outside =>
      entry.separate p (.inl (save_area_inside reserve outside)) h)
  have child : ChildAuthority t sha := by
    refine ⟨by rw [spNat]; omega,by rw [spNat]; omega,?_,?_,?_,?_,?_,?_,entry.shaValid⟩
    · have cap := s.sp.isLt
      rw [spNat]
      omega
    · exact fun p h => read p (entry.stackRead p (scratch_inside s h))
    · exact fun p h => write p (entry.stackWrite p (scratch_inside s h))
    · rw [counter]
      exact fun p h => entry.stackCounter p ⟨scratch_inside s h.1,h.2⟩
    · rw [counter]
      exact caller_counter_valid entry.rootValid
    · exact fun p h => entry.separate p (.inl (scratch_inside s h.1)) (.inr (.inr (.inl h.2)))
  refine
    { child := child
      live := regs.live.trans entry.running
      rootValid := ?_
      keyReadable := ?_
      counterReadable := ?_
      counterWritable := ?_
      scratchKey := ?_
      ownValid := entry.ownValid
      ownLoaded := save_preserves_own entry
      ownScratch := fun p h => entry.separate p (.inl (scratch_inside s h.2)) (.inr (.inl h.1))
      ownCounter := ?_
      shaLoaded := ?_
      shaCounter := ?_
      copyLoaded := copy_image_preserved entry.copyLoaded entry.copyValid
        (fun p h => saved p (.inr (.inr (.inr h))))
      copyValid := entry.copyValid
      copyScratch := fun p h => entry.separate p (.inl (scratch_inside s h.2)) (.inr (.inr (.inr h.1)))
      copyCounter := ?_
      outputValid := out.symm ▸ entry.outputValid
      outputWrite := ?_
      outputScratch := ?_
      outputKey := ?_
      outputCounter := ?_
      outputCode := ?_
      outputWrapper := ?_
      outputSHA := ?_
      copyReturnAligned := ?_
      copyReturnSeparate := ?_ }
  · rw [root]
    exact entry.rootValid
  · intro p h
    rw [key] at h
    exact read p (entry.keyRead p h)
  · intro p h
    rw [counter] at h
    exact read p (entry.counterRead p h)
  · intro p h
    rw [counter] at h
    exact write p (entry.counterWrite p h)
  · rw [key]
    exact fun p h => entry.separate p (.inl (scratch_inside s h.1)) (.inl h.2)
  · rw [counter]
    exact fun p h => entry.separate p (.inr (.inl h.2)) (.inr (.inl h.1))
  · apply codeLoaded_through_cells entry.shaLoaded
    intro i hi
    change i < 896 at hi
    exact saved _ (.inr (.inr (.inl (caller_region_contains_offset (callerImage sha) entry.shaValid i hi))))
  · rw [counter]
    exact fun p h => entry.separate p (.inr (.inl h.2)) (.inr (.inr (.inl h.1)))
  · rw [counter]
    exact fun p h => entry.separate p (.inr (.inl h.2)) (.inr (.inr (.inr h.1)))
  · intro p h
    rw [out] at h
    exact write p (entry.outputWrite p h)
  · rw [out]
    exact fun p h => entry.stackOutput p ⟨scratch_inside s h.2,h.1⟩
  · rw [out,key]
    exact fun p h => entry.separate p (.inr (.inr h.1)) (.inl h.2)
  · rw [out,counter]
    exact fun p h => entry.counterOutput p ⟨h.2,h.1⟩
  · rw [out]
    exact fun p h => entry.separate p (.inr (.inr h.1)) (.inr (.inr (.inr h.2)))
  · rw [out]
    exact fun p h => entry.separate p (.inr (.inr h.1)) (.inr (.inl h.2))
  · rw [out]
    exact fun p h => entry.separate p (.inr (.inr h.1)) (.inr (.inr (.inl h.2)))
  · have cap := entry.ownValid
    change base.toNat + 184 ≤ 2^64 at cap
    have alg := (codeLoaded_iff.mp entry.ownLoaded).1
    change base.toNat % 4 = 0 at alg
    rw [BitVec.toNat_add,show (144#64 : Word).toNat = 144 from rfl,Nat.mod_eq_of_lt (by omega : base.toNat + 144 < 2^64)]
    omega
  · intro hit
    apply entry.wrapperCopy (base + 144#64)
    exact ⟨caller_region_contains_offset (wrapperImage base) entry.ownValid 144 (by change 144 < 184; decide),
      region_of_within (copyImage copy) entry.copyValid hit⟩

end Discv5.Random.ARM64
