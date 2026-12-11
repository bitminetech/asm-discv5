import ImportedProofs.Discv5ReseedARM64.FetchedTrace

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.ARM64.Imported Discv5.ARM64.SHA256

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

theorem observation_append (left right : List (BitVec 32)) (s : State) :
    runWordsObserved (left ++ right) s = (do
      let (mid, first) ← runWordsObserved left s
      let (out, last) ← runWordsObserved right mid
      pure (out, first ++ last)) := by
  induction left generalizing s with
  | nil => simp [runWordsObserved]
  | cons word rest ih =>
    cases decoded : decode word with
    | none => simp [runWordsObserved, decoded]
    | some op =>
      simp only [List.cons_append, runWordsObserved, decoded, Bind.bind, Option.bind, ih,
        pure, Pure.pure]
      generalize runWordsObserved rest (execInstWithSvc noSyscalls op s) = first
      cases first with
      | none => rfl
      | some first =>
        obtain ⟨mid, tr⟩ := first
        dsimp only
        generalize runWordsObserved right mid = last
        cases last with
        | none => rfl
        | some last => obtain ⟨out, tr'⟩ := last; rfl

theorem wrapper_link_fetched {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) :
    FetchedTrace (wrapper base branch) (atCall s)
      [observation (base + 100#64) target (privateSP s) (privateSP s)] (childState s target) := by
  let t := atCall s
  let op := Instr.bl (target - (base + 100#64))
  obtain ⟨sp, _, _, _, pc, live⟩ := child_registers entry
  have preLive : t.status = .Running := live
  have preSP : t.sp = privateSP s := sp
  have loaded := runWords_codeLoaded (prefixWords branch) s t (prefix_sequential branch).permitted
    entry.code (prefix_runs entry)
  have fetched : (wrapper base branch).fetch t.pc = some op := by
    rw [call_pc entry]
    exact (wrapper_fetch base branch ⟨25, by decide⟩).trans entry.relocated.direct
  obtain ⟨actual, decoded, executed⟩ := branch_step base target branch t (call_pc entry) entry.relocated
  have same : actual = op := Option.some.inj (decoded.symm.trans entry.relocated.direct)
  subst actual
  change execInstWithSvc noSyscalls op t = childState s target at executed
  have observer : instructionObservation op t =
      observation (base + 100#64) target (privateSP s) (privateSP s) := by
    unfold instructionObservation
    have prePC : t.pc = base + 100#64 := call_pc entry
    simp only [executed, prePC, preSP, sp, pc]
    rfl
  have evaluated : (wrapper base branch).evalInst op t = execInstWithSvc noSyscalls op t := rfl
  rw [← observer]
  exact .step (Or.inr ⟨_, rfl⟩) preLive (loaded_fetch_of_fetch loaded fetched) evaluated ((evaluated.trans executed).symm ▸ .done _ live)

theorem wrapper_exit_fetched (base : Word) (branch : BitVec 32) (s : State)
    (loaded : (wrapper base branch).CodeLoaded s.mem) (pc : s.pc = base + 104#64)
    (running : s.status = .Running) (aligned : (releaseState s).spAligned = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead ((releaseState s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    FetchedTrace (wrapper base branch) s (exitTrace s.pc s.sp (returned s).pc) (returned s) := by
  have observed := exact_exit_trace branch s aligned canRead
  have code : epilogueWords branch = restoreWords branch ++ [0xd65f03c0#32] := rfl
  have runs : runWords (restoreWords branch) s = some (restored s) := restore_runs branch s aligned canRead
  obtain ⟨events, rawObs⟩ := runWords_observed _ s (restored s) runs
  have live : (restored s).status = .Running := running
  have fetched := wrapper_linear_trace base branch (restoreWords branch) s (restored s) events 26
    (restore_sequential branch) (by change 33 ≤ 34; decide) (restore_identity branch) pc loaded rawObs live
  let op := Instr.ret .x30
  have returnDecode : decode 0xd65f03c0#32 = some op := by decide +kernel
  have returnedSpec : (wrapper base branch).evalInst op (restored s) = returned s := rfl
  have postPC : (restored s).pc = base + 132#64 := by
    change s.pc + 4#64 + 24#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have hasRet : (wrapper base branch).fetch (restored s).pc = some op :=
    by rw [postPC]; exact (wrapper_fetch base branch ⟨33, by decide⟩).trans returnDecode
  have last : FetchedTrace (wrapper base branch) (restored s)
      [instructionObservation op (restored s)] (returned s) :=
    .step (Or.inl (by decide)) live (loaded_fetch_of_fetch loaded hasRet) rfl (returnedSpec.symm ▸ .done _ running)
  rw [code, observation_append, rawObs] at observed
  simp only [runWordsObserved, returnDecode, Bind.bind, Option.bind, pure, Pure.pure,
    Option.some.injEq, Prod.mk.injEq] at observed
  rw [← observed.2]
  exact fetched.append last

def combinedTrace (base target : Word) (s : State) (childTrace : List InstructionObservation) :
    List InstructionObservation :=
  entryTrace base s.sp (s.readReg64 .x0) (s.readReg64 .x1) ++
    [observation (base + 100#64) target (privateSP s) (privateSP s)] ++
    childTrace ++ exitTrace (base + 104#64) (privateSP s) (s.readReg64 .x30)

theorem reseed_fetched {base target : Word} {branch : BitVec 32} {s out : State}
    {fpcr : BitVec 32} {childTrace : List InstructionObservation}
    (entry : Entry base target branch s)
    (result : SerialReseed base target branch s out fpcr childTrace) :
    FetchedTrace (wrapper base branch) s (combinedTrace base target s childTrace) out := by
  obtain ⟨after, rfl, called⟩ := result.importedTrace
  obtain ⟨_, _, _, _, _, live⟩ := child_registers entry
  have preLive : (atCall s).status = .Running := live
  have beforeCall := wrapper_linear_trace base branch (prefixWords branch) s (atCall s) _ 0
    (prefix_sequential branch) (by change 25 ≤ 34; decide) (prefix_identity branch)
    (by simpa using entry.pc) entry.code (exact_entry_trace entry) preLive
  have aligned : (releaseState after).spAligned = true := by
    change (((releaseState after).sp &&& 15#64) == 0#64) = true
    rw [released_stack entry called]
    exact beq_iff_eq.mpr (aligned_stack_delta entry 96 (by decide) (by decide))
  have done := wrapper_exit_fetched base branch after (child_loaded_wrapper entry called)
    (called.returnAddress.trans (child_registers entry).2.2.2.1) called.running aligned (saved_read entry called)
  have pc := called.returnAddress.trans (child_registers entry).2.2.2.1
  have sp := called.abi.stack.trans (child_registers entry).1
  have returnPC : (returned after).pc = s.readReg64 .x30 := saved_word entry called ⟨1, by decide⟩
  rw [pc, sp, returnPC] at done
  exact ((beforeCall.append (wrapper_link_fetched entry)).append (linked_sha_trace entry called)).append done

theorem reseed_public_trace {base target : Word} {branch : BitVec 32} {s t l r : State}
    {lf rf : BitVec 32} {lt rt : List InstructionObservation}
    (left : Entry base target branch s) (right : Entry base target branch t) (view : PublicEntry s t)
    (lresult : SerialReseed base target branch s l lf lt)
    (rresult : SerialReseed base target branch t r rf rt) :
    combinedTrace base target s lt = combinedTrace base target t rt := by
  have stack : privateSP s = privateSP t := by unfold privateSP; rw [view.stack]
  rw [combinedTrace, combinedTrace, view.stack, view.state, view.entropy, view.returnPC, stack,
    reseed_child_public left right view lresult rresult]


end Discv5.Reseed.ARM64
