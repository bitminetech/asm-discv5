import ImportedProofs.Discv5RandomARM64.EntryObservation
import ImportedProofs.Discv5RandomARM64.TailTrace

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (Word releaseState restored returned exitTrace loadsTrace observation linear pairAccess)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem observed_words_append {left right : List (BitVec 32)} {s mid out : State}
    {first last : List InstructionObservation}
    (l : runWordsObserved left s = some (mid,first))
    (r : runWordsObserved right mid = some (out,last)) :
    runWordsObserved (left ++ right) s = some (out,first ++ last) := by
  induction left generalizing s first with
  | nil =>
    simp only [runWordsObserved,Option.some.injEq,Prod.mk.injEq] at l
    obtain ⟨rfl,rfl⟩ := l
    exact r
  | cons word rest ih =>
    cases decodeWord : decode word with
    | none => simp [runWordsObserved,decodeWord] at l
    | some op =>
      obtain ⟨tail,step,rfl⟩ := labeled_observed_cons word rest s mid first op decodeWord l
      simp [runWordsObserved,decodeWord,ih step]

theorem exit_exact_trace {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base + 152#64) (running : s.status = .Running)
    (loaded : (program base calls).CodeLoaded s.mem)
    (aligned : (releaseState s).spAligned = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead ((releaseState s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Trace (program base calls) s (exitTrace s.pc s.sp (returned s).pc) (returned s) := by
  have complete := Discv5.Reseed.ARM64.exact_exit_trace 0 s aligned canRead
  have same : Discv5.Reseed.ARM64.epilogueWords 0 = restore calls ++ [0xd65f03c0] := rfl
  rw [same] at complete
  obtain ⟨events,prefixRun⟩ := runWords_observed (restore calls) s (restored s) (restore_runs _ _ aligned canRead)
  have prefixPath := linear_trace base calls (restore calls) s (restored s) events 38
    (restore_sequential calls) (show 38+7 ≤ 46 by decide) (segment_identity calls 38 7)
    pc loaded prefixRun running
  have addr := (sequential_steps base calls (restore calls) s (restored s) 38
    (restore_sequential calls) (show 38+7 ≤ 46 by decide) (segment_identity calls 38 7)
    pc loaded (restore_runs _ _ aligned canRead) running).2
  have f : (program base calls).fetch (restored s).pc = some (.ret .x30) := by
    rw [addr]
    exact (word_fetch base calls ⟨45,by decide⟩).trans (show decode 0xd65f03c0#32 = _ from by decide +kernel)
  have suffixPath : Trace (program base calls) (restored s) [instructionObservation (.ret .x30) (restored s)]
      (returned s) := .step (.inl (.inl rfl)) running (loaded_fetch_of_fetch loaded f) (.nil _ running)
  have whole : runWordsObserved (restore calls ++ [0xd65f03c0]) s =
      some (returned s, events ++ [instructionObservation (.ret .x30) (restored s)]) := by
    exact observed_words_append prefixRun
      (show runWordsObserved [0xd65f03c0] (restored s) = _ from rfl)
  have eq : events ++ [instructionObservation (.ret .x30) (restored s)] =
      exitTrace s.pc s.sp (returned s).pc := congrArg Prod.snd (Option.some.inj (whole.symm.trans complete))
  exact eq ▸ prefixPath.append suffixPath

theorem final_exact_trace {base sha copy : Word} {calls : BranchWords} {s out : State}
    (entry : Entry base sha copy calls s) (result : LoopEffect base (loopStart s) out)
    (returnPC : (returned out).pc = s.readReg64 .lr) :
    Trace (program base calls) out (exitTrace (base + 152#64) (s.sp - 192#64) (s.readReg64 .lr))
      (returned out) := by
  have aligned : (releaseState out).spAligned = true := by
    apply beq_iff_eq.mpr
    change (releaseState out).sp &&& 15#64 = 0#64
    rw [release_address result]
    apply Discv5.Reseed.ARM64.sp_mask_of_mod (s.writeReg64 .sp (s.sp - 96#64))
    change (s.sp - 96#64).toNat % 16 = 0
    have reserve := entry.reserve
    have spAlign := entry.aligned
    rw [Discv5.Reseed.ARM64.stack_address s 96 (by omega)]
    omega
  have h := exit_exact_trace result.pc result.live (return_image_loaded entry result) aligned
    (read_for_release entry result)
  rw [result.pc,result.stack,(loop_entry_registers s).stack,returnPC] at h
  exact h

theorem exit_observation_bounds {base sha copy : Word} {calls : BranchWords} {s : State}
    (entry : Entry base sha copy calls s) {e : InstructionObservation}
    (member : e ∈ exitTrace (base + 152#64) (s.sp - 192#64) (s.readReg64 .lr)) :
    CallAccess (scope base sha copy s) (observedAccessEvent e) := by
  have saved : s.sp - 192#64 + 96#64 = s.sp - 96#64 := by
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have fetchAt (n : Nat) (hn : n + 4 ≤ 184) (atPC : e.pc = base + BitVec.ofNat 64 n) :
      ∀ i, i < 4 → (scope base sha copy s).protected (e.pc + BitVec.ofNat 64 i) := by
    intro i hi
    rw [atPC]
    exact wrapper_fetch_scope entry.ownValid n i (by omega)
  have stackAt (n i : Nat) (nfit : n + 8 ≤ 96) (ifit : i < 8) :
      (scope base sha copy s).protected (s.sp - 96#64 + BitVec.ofNat 64 n + BitVec.ofNat 64 i) :=
    Or.inr (save_write_scope (base := base) (sha := sha) (copy := copy) entry.reserve n i (by omega : n+i < 96))
  simp only [exitTrace,loadsTrace,saved,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
  apply observation_scope
  · rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply fetchAt 152 (by decide); rfl
    · apply fetchAt 156 (by decide); simp [observation,linear,BitVec.add_assoc]
    · apply fetchAt 160 (by decide); simp [observation,linear,BitVec.add_assoc]
    · apply fetchAt 164 (by decide); simp [observation,linear,BitVec.add_assoc]
    · apply fetchAt 168 (by decide); simp [observation,linear,BitVec.add_assoc]
    · apply fetchAt 172 (by decide); simp [observation,linear,BitVec.add_assoc]
    · apply fetchAt 176 (by decide); simp [observation,BitVec.add_assoc]
    · apply fetchAt 180 (by decide); simp [observation,BitVec.add_assoc]
  · intro a ha i hi
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [linear,observation,pairAccess,List.mem_cons,List.not_mem_nil,or_false] at ha
    all_goals
      rcases ha with rfl|rfl
      change i < 8 at hi
    · exact stackAt 80 i (by decide) hi
    · change (scope base sha copy s).protected (s.sp - 96#64 + 80#64 + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc (s.sp - 96#64) (80#64) (8#64)]
      exact stackAt 88 i (by decide) hi
    · exact stackAt 64 i (by decide) hi
    · change (scope base sha copy s).protected (s.sp - 96#64 + 64#64 + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc (s.sp - 96#64) (64#64) (8#64)]
      exact stackAt 72 i (by decide) hi
    · exact stackAt 48 i (by decide) hi
    · change (scope base sha copy s).protected (s.sp - 96#64 + 48#64 + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc (s.sp - 96#64) (48#64) (8#64)]
      exact stackAt 56 i (by decide) hi
    · exact stackAt 32 i (by decide) hi
    · change (scope base sha copy s).protected (s.sp - 96#64 + 32#64 + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc (s.sp - 96#64) (32#64) (8#64)]
      exact stackAt 40 i (by decide) hi
    · exact stackAt 16 i (by decide) hi
    · change (scope base sha copy s).protected (s.sp - 96#64 + 16#64 + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc (s.sp - 96#64) (16#64) (8#64)]
      exact stackAt 24 i (by decide) hi
    · have hz : BitVec.ofNat 64 0 = 0#64 := rfl
      simpa only [hz, BitVec.add_zero] using
        (stackAt 0 i (by decide) hi : (scope base sha copy s).protected
          (s.sp - 96#64 + BitVec.ofNat 64 0 + BitVec.ofNat 64 i))
    · exact stackAt 8 i (by decide) hi

end Discv5.Random.ARM64
