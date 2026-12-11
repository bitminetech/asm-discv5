import ImportedProofs.Discv5RandomARM64.LocalTrace
import ImportedProofs.Discv5ReseedARM64.WrapperTrace

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (Word observeDecoded observed_decoded observed_save observed_allocate
  saveTrace allocateTrace linear savePrefix allocation enteredState beforeBody sp_mask_of_mod stack_address)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def entryObservations (base sp : Word) : List InstructionObservation :=
  saveTrace base sp 96#64 ++ allocateTrace (base + 28#64) (sp - 96#64) ++
    [linear (base + 36#64) (sp - 192#64), linear (base + 40#64) (sp - 192#64)]

private theorem save_grants {base sha copy : Word} {calls : BranchWords} {s : State}
    (entry : Entry base sha copy calls s) :
    ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  exact caller_region_write s.mem (savedArea s) (save_area_valid s entry.reserve)
    (fun p hp => entry.stackWrite p (save_area_inside entry.reserve hp)) (8 * i.val) 8
    (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

private theorem move_observations (s : State) :
    runWordsObserved [0xaa0103f4,0xaa0203f5] s =
      some (moveArguments s,[linear s.pc s.sp, linear (s.pc + 4#64) s.sp]) := by
  rw [observed_decoded [0xaa0103f4,0xaa0203f5]
    [.logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
     .logicalShift .W64 .ORR .x21 .xzr .x2 .LSL 0] s (by decide +kernel)]
  simp (config := {decide := true}) [runDecoded, moveArguments, observeDecoded, instructionObservation,
    dataAccesses, Discv5.Reseed.ARM64.linear, Discv5.Reseed.ARM64.observation,
    execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, State.readReg,
    State.writeReg, State.writeReg64, State.readReg64, State.advancePC, State.setPC,
    RegFile.write, RegFile.read, BitVec.add_assoc]

theorem entry_exact_trace {base sha copy : Word} {calls : BranchWords} {s : State}
    (entry : Entry base sha copy calls s) :
    Trace (program base calls) s (entryObservations base s.sp) (loopStart s) := by
  have frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64 := by
    apply sp_mask_of_mod (s.writeReg64 .sp (s.sp - 96#64))
    change (s.sp - 96#64).toNat % 16 = 0
    rw [stack_address s 96 (by have := entry.reserve; omega)]
    have := entry.aligned
    omega
  have savedRun : runWordsObserved (savePrefix 0) s =
      some (enteredState s 96,saveTrace base s.sp 96#64) := by
    rw [observed_decoded _ (Discv5.Reseed.ARM64.saveCode 96#64) _ (by decide +kernel)]
    rw [observed_save s _ (beq_iff_eq.mpr (sp_mask_of_mod s entry.aligned)) frameAligned
      (save_grants entry), entry.pc]
    have same := entry_save entry
    rw [runWords_decode] at same
    change some (runDecoded (Discv5.Reseed.ARM64.saveCode 96#64) s) = _ at same
    rw [Option.some.inj same]
  have savedPC : (enteredState s 96).pc = base + 28#64 := by
    change s.pc + 28#64 = _
    rw [entry.pc]
  have allocated : runWordsObserved (allocation 0) (enteredState s 96) =
      some (beforeBody s,allocateTrace (base + 28#64) (s.sp - 96#64)) := by
    rw [observed_decoded _ Discv5.Reseed.ARM64.allocateCode _ (by decide +kernel),
      observed_allocate, savedPC]
    have same := Discv5.Reseed.ARM64.run_allocate 0 s
    rw [runWords_decode] at same
    change some (runDecoded Discv5.Reseed.ARM64.allocateCode (enteredState s 96)) = _ at same
    rw [Option.some.inj same]
    rfl
  have bodyPC : (beforeBody s).pc = base + 36#64 := by
    rw [Discv5.Reseed.ARM64.beforeBody_pc, entry.pc]
  have bodySP : (beforeBody s).sp = s.sp - 192#64 := rfl
  have moved := move_observations (beforeBody s)
  rw [bodyPC,bodySP] at moved
  have start := linear_trace base calls (segment calls 0 7) s (enteredState s 96) _ 0
    (show SequentialWords (savePrefix 0) by apply sequentialWords_of_all; decide +kernel)
    (show 0+7 ≤ 46 by decide) (segment_identity calls 0 7)
    (by simpa using entry.pc) entry.ownLoaded savedRun (show (enteredState s 96).status = .Running from entry.running)
  have middle := linear_trace base calls (segment calls 7 2) (enteredState s 96) (beforeBody s) _ 7
    (show SequentialWords (allocation 0) by apply sequentialWords_of_all; decide +kernel)
    (show 7+2 ≤ 46 by decide) (segment_identity calls 7 2)
    savedPC (save_preserves_own entry) allocated (show (beforeBody s).status = .Running from entry.running)
  have tail := linear_trace base calls (segment calls 9 2) (beforeBody s) (loopStart s) _ 9
    (show SequentialWords ([0xaa0103f4,0xaa0203f5] : List (BitVec 32)) by
      apply sequentialWords_of_all; decide +kernel)
    (show 9+2 ≤ 46 by decide) (segment_identity calls 9 2)
    bodyPC (save_preserves_own entry) moved (show (loopStart s).status = .Running from entry.running)
  simpa only [entryObservations,List.append_assoc,BitVec.add_assoc] using start.append (middle.append tail)

theorem observation_scope {scope : BorrowScope} {e : InstructionObservation}
    (fetch : ∀ i, i < 4 → scope.protected (e.pc + BitVec.ofNat 64 i))
    (data : ∀ a ∈ e.accesses, ∀ i, i < a.bytes →
      if a.write then scope.exclusive (a.address + BitVec.ofNat 64 i)
      else scope.protected (a.address + BitVec.ofNat 64 i)) :
    CallAccess scope (observedAccessEvent e) := by
  refine ⟨?_,?_,fun _ h => h,fun _ h => h⟩
  · rintro _ (⟨i,hi,rfl⟩ | ⟨a,ha,w,i,hi,rfl⟩)
    · exact fetch i hi
    · simpa only [w, Bool.false_eq_true, ↓reduceIte] using data a ha i hi
  · rintro _ ⟨a,ha,w,i,hi,rfl⟩
    simpa only [w, ↓reduceIte] using data a ha i hi

theorem wrapper_fetch_scope {base sha copy : Word} {entry : State}
    (valid : (wrapperImage base).Valid) (n i : Nat) (off : n + i < 184) :
    (scope base sha copy entry).protected (base + BitVec.ofNat 64 n + BitVec.ofNat 64 i) := by
  refine .inl (.inr (.inl ?_))
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (wrapperImage base) valid (n+i) off

theorem save_write_scope {base sha copy : Word} {entry : State}
    (reserve : 608 ≤ entry.sp.toNat) (n i : Nat) (off : n + i < 96) :
    (scope base sha copy entry).exclusive
      (entry.sp - 96#64 + BitVec.ofNat 64 n + BitVec.ofNat 64 i) := by
  refine .inl (save_area_inside reserve ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (savedArea entry) (save_area_valid entry reserve) (n+i) off

theorem entry_observation_bounds {base sha copy : Word} {calls : BranchWords} {s : State}
    (entry : Entry base sha copy calls s) {e : InstructionObservation}
    (member : e ∈ entryObservations base s.sp) :
    CallAccess (scope base sha copy s) (observedAccessEvent e) := by
  have fetchAt (n : Nat) (hn : n + 4 ≤ 184) (atPC : e.pc = base + BitVec.ofNat 64 n) :
      ∀ i, i < 4 → (scope base sha copy s).protected (e.pc + BitVec.ofNat 64 i) := by
    intro i hi
    rw [atPC]
    exact wrapper_fetch_scope entry.ownValid n i (by omega)
  have stackAt (n i : Nat) (nfit : n + 8 ≤ 96) (ifit : i < 8) :=
    save_write_scope (base := base) (sha := sha) (copy := copy) entry.reserve n i (by omega : n+i < 96)
  simp only [entryObservations,saveTrace,allocateTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  apply observation_scope
  · rcases member with (((h|h|h|h|h|h|h)|(h|h))|(h|h)) <;> subst e
    · exact fetchAt 0 (by decide) (by simp [Discv5.Reseed.ARM64.observation])
    · exact fetchAt 4 (by decide) rfl
    · exact fetchAt 8 (by decide) rfl
    · exact fetchAt 12 (by decide) rfl
    · exact fetchAt 16 (by decide) rfl
    · exact fetchAt 20 (by decide) rfl
    · exact fetchAt 24 (by decide) rfl
    · exact fetchAt 28 (by decide) rfl
    · exact fetchAt 32 (by decide) (by simp [Discv5.Reseed.ARM64.linear,
        Discv5.Reseed.ARM64.observation,BitVec.add_assoc])
    · exact fetchAt 36 (by decide) rfl
    · exact fetchAt 40 (by decide) rfl
  · intro a ha i hi
    rcases member with (((h|h|h|h|h|h|h)|(h|h))|(h|h)) <;> subst e
    all_goals
      simp only [Discv5.Reseed.ARM64.linear,Discv5.Reseed.ARM64.observation,
        Discv5.Reseed.ARM64.pairAccess,List.mem_cons,List.not_mem_nil,or_false] at ha
    all_goals
      rcases ha with rfl|rfl
      simp only [↓reduceIte]
      change i < 8 at hi
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using stackAt 0 i (by decide) hi
    · exact stackAt 8 i (by decide) hi
    · exact stackAt 16 i (by decide) hi
    · change (scope base sha copy s).exclusive
        (s.sp - 96#64 + 16#64 + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc (s.sp - 96#64) (16#64) (8#64)]
      exact stackAt 24 i (by decide) hi
    · exact stackAt 32 i (by decide) hi
    · change (scope base sha copy s).exclusive
        (s.sp - 96#64 + 32#64 + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc (s.sp - 96#64) (32#64) (8#64)]
      exact stackAt 40 i (by decide) hi
    · exact stackAt 48 i (by decide) hi
    · change (scope base sha copy s).exclusive
        (s.sp - 96#64 + 48#64 + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc (s.sp - 96#64) (48#64) (8#64)]
      exact stackAt 56 i (by decide) hi
    · exact stackAt 64 i (by decide) hi
    · change (scope base sha copy s).exclusive
        (s.sp - 96#64 + 64#64 + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc (s.sp - 96#64) (64#64) (8#64)]
      exact stackAt 72 i (by decide) hi
    · exact stackAt 80 i (by decide) hi
    · change (scope base sha copy s).exclusive
        (s.sp - 96#64 + 80#64 + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc (s.sp - 96#64) (80#64) (8#64)]
      exact stackAt 88 i (by decide) hi

end Discv5.Random.ARM64
