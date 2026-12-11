import ImportedProofs.Discv5HashARM64.Return

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode enteredState writeWords_canWrite)
open Crypto.Keccak256.ARM64 (trace runRoundCode)

set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

def observation (pc nextPC stack nextStack : Address) (accesses : List DataAccess := []) : InstructionObservation :=
  ⟨pc, nextPC, stack, nextStack, accesses⟩

def linear (pc stack : Address) (accesses : List DataAccess := []) : InstructionObservation :=
  observation pc (pc + 4#64) stack stack accesses

def pairAccess (write : Bool) (p : Address) : List DataAccess :=
  [⟨write, p, 8⟩, ⟨write, p + 8#64, 8⟩]

private theorem trace_aligned_setMem (s : State) (m : Memory) :
    (s.setMem m).spAligned = s.spAligned := rfl

private theorem trace_aligned_stack (s : State) (sp : Address) :
    (s.writeReg64 .sp sp).spAligned = ((sp &&& 15#64) == 0#64) := rfl

def saveTrace (pc stack frame : Address) : List InstructionObservation :=
  let saved := stack - frame
  [observation pc (pc + 4#64) stack saved (pairAccess true saved),
    linear (pc + 4#64) saved,
    linear (pc + 8#64) saved (pairAccess true (saved + 16#64)),
    linear (pc + 12#64) saved (pairAccess true (saved + 32#64)),
    linear (pc + 16#64) saved (pairAccess true (saved + 48#64)),
    linear (pc + 20#64) saved (pairAccess true (saved + 64#64)),
    linear (pc + 24#64) saved (pairAccess true (saved + 80#64))]

set_option linter.unusedSimpArgs false in
theorem observed_save (s : State) (frame : Address)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - frame) &&& 15#64 = 0#64)
    (canWrite : ∀ i : Fin 12, s.mem.canWrite (s.sp - frame + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    trace (saveCode frame) s = saveTrace s.pc s.sp frame := by
  have w0 : s.mem.canWrite (s.sp - frame) 8 = true := by simpa using canWrite ⟨0, by decide⟩
  have w1 : s.mem.canWrite (s.sp - frame + 8#64) 8 = true := canWrite ⟨1, by decide⟩
  have w2 : s.mem.canWrite (s.sp - frame + 16#64) 8 = true := canWrite ⟨2, by decide⟩
  have w3 : s.mem.canWrite (s.sp - frame + 24#64) 8 = true := canWrite ⟨3, by decide⟩
  have w4 : s.mem.canWrite (s.sp - frame + 32#64) 8 = true := canWrite ⟨4, by decide⟩
  have w5 : s.mem.canWrite (s.sp - frame + 40#64) 8 = true := canWrite ⟨5, by decide⟩
  have w6 : s.mem.canWrite (s.sp - frame + 48#64) 8 = true := canWrite ⟨6, by decide⟩
  have w7 : s.mem.canWrite (s.sp - frame + 56#64) 8 = true := canWrite ⟨7, by decide⟩
  have w8 : s.mem.canWrite (s.sp - frame + 64#64) 8 = true := canWrite ⟨8, by decide⟩
  have w9 : s.mem.canWrite (s.sp - frame + 72#64) 8 = true := canWrite ⟨9, by decide⟩
  have w10 : s.mem.canWrite (s.sp - frame + 80#64) 8 = true := canWrite ⟨10, by decide⟩
  have w11 : s.mem.canWrite (s.sp - frame + 88#64) 8 = true := canWrite ⟨11, by decide⟩
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc] at frameAligned w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11
  simp (config := { decide := true, maxDischargeDepth := 64 }) [saveCode, trace, instructionObservation, dataAccesses, observation, linear, pairAccess,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.writeSized,
    aligned, frameAligned, trace_aligned_stack, trace_aligned_setMem, BitVec.add_assoc, BitVec.sub_eq_add_neg,
    addWithCarry64_add, Arm64.Reg.x29, Arm64.Reg.lr, Arm64.Reg.x19, Arm64.Reg.x20,
    Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26,
    Arm64.Reg.x27, Arm64.Reg.x28, saveTrace,
    w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11]
theorem trace_append (left right : List Instr) (s : State) :
    trace (left ++ right) s = trace left s ++ trace right (runRoundCode left s) := by
  induction left generalizing s with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.cons_append, trace, runRoundCode, List.foldl_cons, List.cons.injEq, true_and]
    exact ih _

def prepareTrace (pc stack : Address) : List InstructionObservation :=
  [linear pc stack, linear (pc + 4#64) stack,
    linear (pc + 8#64) stack, linear (pc + 12#64) stack [⟨true, stack, 8⟩],
    linear (pc + 16#64) stack, linear (pc + 20#64) stack [⟨true, stack + 8#64, 8⟩],
    linear (pc + 24#64) stack [⟨true, stack + 16#64, 8⟩],
    linear (pc + 28#64) stack, linear (pc + 32#64) stack, linear (pc + 36#64) stack]

set_option linter.unusedSimpArgs false in
theorem observed_prepare (s : State) (aligned : s.spAligned = true)
    (h0 : s.mem.canWrite s.sp 8 = true)
    (h8 : s.mem.canWrite (s.sp + 8#64) 8 = true)
    (h16 : s.mem.canWrite (s.sp + 16#64) 8 = true) :
    trace prepare s = prepareTrace s.pc s.sp := by
  change (s.sp &&& 15#64 == 0#64) = true at aligned
  simp (config := {decide := true, maxDischargeDepth := 64}) [prepare, prepareTrace, trace,
    instructionObservation, dataAccesses, observation, linear, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, execMoveWide, execStr, execAddSubImm, evalAddSub, addWithCarry64_add,
    State.readReg, State.writeReg, State.setMem, State.spAligned, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.writeSized, MemWidth.bytes, aligned,
    trace_aligned_setMem, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x9, Reg.x19, Reg.x20,
    h0, h8, h16, BitVec.add_assoc]

def prefixTrace (pc sp : Address) : List InstructionObservation :=
  let saved := sp - 96#64
  let scratch := sp - 432#64
  saveTrace pc sp 96#64 ++ [observation (pc + 28#64) (pc + 32#64) saved scratch] ++
    prepareTrace (pc + 32#64) scratch

theorem observed_prefix (s : State) (entry : StackEntry s) :
    trace (prologue ++ prepare) s = prefixTrace s.pc s.sp := by
  have alignSave : savedArea s &&& 15#64 = 0#64 := stack_mask entry 96 (by decide) (by decide)
  have alignHeader : (beforeHeader s).spAligned = true := by
    apply beq_iff_eq.mpr
    exact stack_mask entry 432 (by decide) (by decide)
  have saves (i : Nat) (bounds : i < 12) :
      s.mem.canWrite (savedArea s + BitVec.ofNat 64 (8*i)) 8 = true :=
    stack_write entry 96 96 (8*i) 8 (by decide) (by decide) (by omega)
  have writes (off : Nat) (bounds : off + 8 ≤ 24) :
      (beforeHeader s).mem.canWrite (stackInputAddress s + BitVec.ofNat 64 off) 8 = true := by
    change (spill s).canWrite _ _ = _
    unfold spill Crypto.HMACSHA256.ARM64.frameMem
    rw [writeWords_canWrite]
    exact stack_write entry 432 24 off 8 (by decide) (by decide) bounds
  have h0 : (beforeHeader s).mem.canWrite (beforeHeader s).sp 8 = true := by
    have grant := writes 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using grant
  have header := observed_prepare (beforeHeader s) alignHeader h0 (writes 8 (by decide)) (writes 16 (by decide))
  have state := prologue_effect s entry.aligned alignSave saves
  change runRoundCode prologue s = beforeHeader s at state
  have shape : prologue = saveCode 96#64 ++ [.addSubImm .W64 .SUB .sp .sp 336 false] := rfl
  have saved := observed_save s 96#64 entry.aligned alignSave (fun i => saves i.val i.isLt)
  have enter : runRoundCode (saveCode 96#64) s = enteredState s 96#64 :=
    Crypto.HMACSHA256.ARM64.enter_code s 96#64 entry.aligned alignSave (fun i => saves i.val i.isLt)
  rw [trace_append, state, header, shape, trace_append, saved, enter]
  have difference : (s.sp - 96#64) - 336#64 = s.sp - 432#64 := by rw [BitVec.sub_sub]; rfl
  have alloc : (AddWithCarry64 (s.sp - 96#64) (~~~336#64) true).1 = stackInputAddress s := by
    rw [addWithCarry64_sub, difference, stackInputAddress]
  change (AddWithCarry64 (s.sp - 96#64) 18446744073709551279#64 true).1 = stackInputAddress s at alloc
  simp (config := {decide := true}) [prefixTrace, trace, instructionObservation, dataAccesses,
    observation, beforeHeader, enteredState, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, State.setMem, State.setPC, State.advancePC, alloc,
    savedArea, stackInputAddress, BitVec.add_assoc, List.append_assoc]

def returnTrace (pc sp link : Address) : List InstructionObservation :=
  let spill := sp + 336#64
  let callerStack := spill + 96#64
  [observation pc (pc + 4#64) sp spill,
    linear (pc + 4#64) spill (pairAccess false (spill + 80#64)),
    linear (pc + 8#64) spill (pairAccess false (spill + 64#64)),
    linear (pc + 12#64) spill (pairAccess false (spill + 48#64)),
    linear (pc + 16#64) spill (pairAccess false (spill + 32#64)),
    linear (pc + 20#64) spill (pairAccess false (spill + 16#64)),
    observation (pc + 24#64) (pc + 28#64) spill callerStack (pairAccess false spill),
    observation (pc + 28#64) link callerStack callerStack]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
set_option linter.unusedSimpArgs false in
theorem observed_epilogue (s : State)
    (aligned : ({s with sp := s.sp + 336#64} : State).spAligned = true)
    (readable : ∀ i < 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (336 + 8*i)) 8 = true) :
    trace epilogue s = returnTrace s.pc s.sp (reload s).pc := by
  change ((s.sp + 336#64) &&& 15#64 == 0#64) = true at aligned
  have rd0 : s.mem.canRead (s.sp + 336#64) 8 = true := readable 0 (by decide)
  have rd1 : s.mem.canRead (s.sp + 344#64) 8 = true := readable 1 (by decide)
  have rd2 : s.mem.canRead (s.sp + 352#64) 8 = true := readable 2 (by decide)
  have rd3 : s.mem.canRead (s.sp + 360#64) 8 = true := readable 3 (by decide)
  have rd4 : s.mem.canRead (s.sp + 368#64) 8 = true := readable 4 (by decide)
  have rd5 : s.mem.canRead (s.sp + 376#64) 8 = true := readable 5 (by decide)
  have rd6 : s.mem.canRead (s.sp + 384#64) 8 = true := readable 6 (by decide)
  have rd7 : s.mem.canRead (s.sp + 392#64) 8 = true := readable 7 (by decide)
  have rd8 : s.mem.canRead (s.sp + 400#64) 8 = true := readable 8 (by decide)
  have rd9 : s.mem.canRead (s.sp + 408#64) 8 = true := readable 9 (by decide)
  have rd10 : s.mem.canRead (s.sp + 416#64) 8 = true := readable 10 (by decide)
  have rd11 : s.mem.canRead (s.sp + 424#64) 8 = true := readable 11 (by decide)
  simp (config := { decide := true }) [epilogue, reload, trace, returnTrace, instructionObservation, dataAccesses,
    observation, linear, pairAccess, MemWidth.bytes, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLdp, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setMem, Arm64.Memory.readSized,
    Arm64.State.spAligned, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.Reg.x29, Arm64.Reg.lr, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21,
    Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27,
    Arm64.Reg.x28, addWithCarry64_add, BitVec.add_assoc,
    aligned,rd0,rd1,rd2,rd3,rd4,rd5,rd6,rd7,rd8,rd9,rd10,rd11]

def selectorTrace (pc stack sha keccak : Address) (mode : Address) : List InstructionObservation :=
  let branch := if mode = 0#64 then pc + 12#64 else pc + 20#64
  let target := if mode = 0#64 then sha else keccak
  [linear pc stack, linear (pc + 4#64) stack,
    observation (pc + 8#64) branch stack stack,
    observation branch target stack stack]

set_option linter.unusedSimpArgs false in
theorem observed_selector (s : State) (sha keccak : Address) :
    trace (dispatch ++ [.bl ((if s.readReg64 .x20 = 0#64 then sha else keccak) -
      (selectDigest s).pc)]) s =
      selectorTrace s.pc s.sp sha keccak (s.readReg64 .x20) := by
  by_cases branch : s.regs.regs 20#5 = 0#64 <;>
    simp (config := {decide := true}) [dispatch, trace, instructionObservation, dataAccesses,
      selectorTrace, observation, linear, execInstWithSvc, execAddSubImm, execLogicalShift,
      evalAddSub, evalLogical, shiftVal, shift64, State.readReg, State.writeReg, State.setPC,
      State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      Reg.x0, Reg.x1, Reg.x19, Reg.x20, Reg.lr, selectDigest, digestArguments, branch,
      BitVec.add_assoc]
  all_goals rw [← BitVec.add_assoc, BitVec.add_comm, BitVec.sub_add_cancel]

theorem decoded_observed (raw : List (BitVec 32)) (decoded : List Instr) (s : State)
    (agrees : raw.mapM decode = some decoded) :
    runWordsObserved raw s = some (runRoundCode decoded s, trace decoded s) := by
  induction raw generalizing decoded s with
  | nil =>
    have same : [] = decoded := Option.some.inj agrees
    subst decoded
    rfl
  | cons w ws ih =>
    cases headEq : decode w with
    | none => simp [List.mapM_cons, headEq] at agrees
    | some instr =>
      cases tailEq : ws.mapM decode with
      | none => simp [List.mapM_cons, headEq, tailEq] at agrees
      | some rest =>
        have same : instr :: rest = decoded := by
          simpa only [List.mapM_cons, headEq, Bind.bind, Option.bind, tailEq, pure, Pure.pure, Option.some.injEq] using agrees
        subst decoded
        simp only [runWordsObserved, headEq, Bind.bind, Option.bind, ih rest _ tailEq, pure, Pure.pure,
          runRoundCode, List.foldl_cons, trace]

theorem observed_append {p : Program} {s mid out : State} {a b : List InstructionObservation}
    (head : ObservedSteps p s a mid) (tail : ObservedSteps p mid b out) :
    ObservedSteps p s (a ++ b) out := by
  induction head with
  | nil => exact tail
  | step op live fetched _ ih => exact .step op live fetched (ih tail)

theorem observed_copy_entry {base target : Address} {calls : CallWords} {s : State}
    (entry : RawCopyEntry base target calls s) :
    ObservedSteps (program base calls) s
      (prefixTrace s.pc s.sp ++ [observation (s.pc + 72#64) target
        (stackInputAddress s) (stackInputAddress s)]) (copyState s target) := by
  have observed := decoded_observed (prefixWords calls) (prologue ++ prepare) s (prefix_decoded calls)
  rw [prefix_effect s entry.stack, observed_prefix s entry.stack] at observed
  have before := (wrapper_sequential_observed base calls (prefixWords calls) s (copyArguments s)
    0 (prefix_sequential calls) (by change 18 ≤ 33; decide) (prefix_identity calls)
    (by simpa using entry.atBase) entry.wrapperLoaded observed entry.running).1
  have pc : (copyArguments s).pc = base + 72#64 := congrArg (· + 72#64) entry.atBase
  have site := wrapper_fetch base calls ⟨18, by decide⟩
  change (program base calls).fetch (base + 72#64) = decode calls.copy at site
  rw [entry.copyReloc] at site
  change (program base calls).fetch (base + 72#64) = _ at site
  have indexed := (congrArg (program base calls).fetch pc).trans site
  have atCall := loaded_fetch_of_fetch (copy_arguments_step entry.stack entry.atBase entry.wrapperLoaded entry.running).2 indexed
  have displacement : (copyArguments s).pc + (target - (base + 72#64)) = target := by
    rw [pc, BitVec.add_comm, BitVec.sub_add_cancel]
  have after : (program base calls).evalInst (.bl (target - (base + 72#64))) (copyArguments s) = copyState s target := by
    change ((copyArguments s).writeReg64 .lr ((copyArguments s).pc + 4#64)).setPC
      ((copyArguments s).pc + (target - (base + 72#64))) = _
    rw [displacement]
    rfl
  have event : instructionObservation (.bl (target - (base + 72#64))) (copyArguments s) =
      observation (s.pc + 72#64) target (stackInputAddress s) (stackInputAddress s) := by
    simp only [instructionObservation, execInstWithSvc, dataAccesses, observation, displacement]
    rfl
  have step : ObservedSteps (program base calls) (copyArguments s)
      [instructionObservation (.bl (target - (base + 72#64))) (copyArguments s)] (copyState s target) :=
    .step (.call _) entry.running atCall (after.symm ▸ ObservedSteps.nil _)
  rw [event] at step
  exact observed_append before step

theorem observed_restore_steps (base : Address) (calls : CallWords) (s : State)
    (loaded : (program base calls).CodeLoaded s.mem) (pc : s.pc = base + 100#64)
    (running : s.status = .Running)
    (aligned : ({s with sp := s.sp + 336#64} : State).spAligned = true)
    (readable : ∀ i < 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (336 + 8*i)) 8 = true) :
    ObservedSteps (program base calls) s (returnTrace s.pc s.sp (reload s).pc) (reload s) := by
  let mid := (reload s).setPC (s.pc + 28#64)
  have sequential : SequentialWords (restoreWords calls) := by
    apply sequentialWords_of_all
    change ([0x910543ff#32, 0xa94573fb#32, 0xa9446bf9#32, 0xa94363f7#32,
      0xa9425bf5#32, 0xa94153f3#32, 0xa8c67bfd#32].all fun word =>
      (Option.map sequentialInstruction (decode word)).getD false) = true
    decide +kernel
  have identity (i : Nat) (fit : i < (restoreWords calls).length) :
      (restoreWords calls)[i] = (words calls)[25+i]! := by
    have small : i < 7 := fit
    have covered : 25+i < (words calls).length := by change 25+i < 33; omega
    simp only [restoreWords, List.getElem_take, List.getElem_drop]
    rw [getElem!_pos (words calls) _ covered]
  have decoded : (restoreWords calls).mapM decode = some (epilogue.take 7) := by
    change [0x910543ff#32, 0xa94573fb#32, 0xa9446bf9#32, 0xa94363f7#32,
      0xa9425bf5#32, 0xa94153f3#32, 0xa8c67bfd#32].mapM decode = some (epilogue.take 7)
    decide +kernel
  have observed := decoded_observed (restoreWords calls) _ s decoded
  rw [epilogue_prefix_effect s aligned readable] at observed
  obtain ⟨throughLoads, atRet⟩ := wrapper_sequential_observed base calls (restoreWords calls) s mid 25 sequential
    (by change 32 ≤ 33; decide) identity pc loaded observed running
  have retPC : mid.pc = base + 128#64 := atRet
  have fetch : (program base calls).fetch mid.pc = some (.ret .lr) := by
    rw [retPC]
    exact (wrapper_fetch base calls ⟨32, by decide⟩).trans
      (show decode 0xd65f03c0#32 = _ from by decide +kernel)
  have same : (program base calls).evalInst (.ret .lr) mid = reload s := rfl
  have transition : ObservedSteps (program base calls) mid [instructionObservation (.ret .lr) mid] (reload s) :=
    .step (.permitted rfl) (show mid.status = .Running from running)
      (loaded_fetch_of_fetch (show (program base calls).CodeLoaded mid.mem from loaded) fetch)
      (same.symm ▸ ObservedSteps.nil _)
  have traceShape : trace epilogue s = trace (epilogue.take 7) s ++ [instructionObservation (.ret .lr) mid] := by
    have shape : epilogue = epilogue.take 7 ++ [.ret .lr] := rfl
    conv_lhs => rw [shape]
    rw [trace_append, epilogue_prefix_effect s aligned readable]
    rfl
  rw [← observed_epilogue s aligned readable, traceShape]
  exact observed_append throughLoads transition

theorem observed_digest_entry {s copied : State} {base sha keccak : Address} {calls : CallWords}
    (args : CopyReturn s copied) (resume : copied.pc = base + 76#64)
    (loaded : (program base calls).CodeLoaded copied.mem) (running : copied.status = .Running)
    (relocations : DigestRelocations base sha keccak calls) :
    ObservedSteps (program base calls) copied
      (selectorTrace copied.pc (stackInputAddress s) sha keccak (selector s))
      (digestChild s copied sha keccak) := by
  let prepared := digestArguments copied
  let selected := selectDigest copied
  let branch : Instr := .cbz .W64 true .x20 12#64
  let target := digestTarget s sha keccak
  let call : Instr := .bl (target - selected.pc)
  have fixed : digestArgumentWords calls = [0x910003e0, 0xaa1303e1] := rfl
  have sequential : SequentialWords (digestArgumentWords calls) := by
    rw [fixed]
    apply sequentialWords_of_all
    decide +kernel
  have identity (i : Nat) (fit : i < (digestArgumentWords calls).length) :
      (digestArgumentWords calls)[i] = (words calls)[19 + i]! := by
    have small : i < 2 := fit
    have covered : 19+i < (words calls).length := by change 19+i < 33; omega
    simp only [digestArgumentWords, List.getElem_take, List.getElem_drop]
    rw [getElem!_pos (words calls) _ covered]
  have decoded : (digestArgumentWords calls).mapM decode = some (dispatch.take 2) := by
    rw [fixed]
    decide +kernel
  have prepEq : runRoundCode (dispatch.take 2) copied = prepared := by
    simp (config := {decide := true}) [dispatch, runRoundCode, execInstWithSvc, execAddSubImm,
      execLogicalShift, evalAddSub, evalLogical, shiftVal, shift64, State.readReg, State.writeReg,
      addWithCarry64_add, digestArguments, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x19, BitVec.add_assoc, prepared]
  have observed := decoded_observed _ _ copied decoded
  rw [prepEq] at observed
  have ⟨argumentsPath, nextPC⟩ := wrapper_sequential_observed base calls (digestArgumentWords calls) copied prepared 19
    sequential (by change 21 ≤ 33; decide) identity resume loaded observed running
  have branchWord : (program base calls).fetch (base + 84#64) = some branch :=
    (wrapper_fetch base calls ⟨21, by decide⟩).trans
      (show decode 0xb5000074#32 = some branch from by decide +kernel)
  have branchAt : (program base calls).fetch prepared.pc = some branch :=
    (congrArg (program base calls).fetch nextPC).trans branchWord
  have branchEffect : (program base calls).evalInst branch prepared = selected := by
    have full := dispatch_effect copied
    have shape : dispatch = dispatch.take 2 ++ [branch] := rfl
    rw [shape, runRoundCode, List.foldl_append] at full
    change execInstWithSvc noSyscalls branch (runRoundCode (dispatch.take 2) copied) = selected at full
    rw [prepEq] at full
    exact full
  have branchSteps : ObservedSteps (program base calls) prepared [instructionObservation branch prepared] selected :=
    .step (.permitted rfl) running (loaded_fetch_of_fetch (show (program base calls).CodeLoaded prepared.mem from loaded) branchAt)
      (branchEffect.symm ▸ ObservedSteps.nil _)
  have callAt : (program base calls).fetch selected.pc = some call := by
    rw [show selected.pc = _ from select_pc args resume, wrapper_fetch]
    exact select_targets args resume relocations
  have callEffect : (program base calls).evalInst call selected = digestChild s copied sha keccak := by
    change (selected.writeReg64 .lr (selected.pc + 4#64)).setPC (selected.pc + (target - selected.pc)) = _
    rw [BitVec.add_comm selected.pc (target - selected.pc), BitVec.sub_add_cancel]
    rfl
  have callSteps : ObservedSteps (program base calls) selected [instructionObservation call selected]
      (digestChild s copied sha keccak) :=
    .step (.call _) running (loaded_fetch_of_fetch (show (program base calls).CodeLoaded selected.mem from loaded) callAt)
      (callEffect.symm ▸ ObservedSteps.nil _)
  have sameObs : trace (dispatch ++ [call]) copied =
      trace (dispatch.take 2) copied ++ [instructionObservation branch prepared, instructionObservation call selected] := by
    have shape : dispatch ++ [call] = (dispatch.take 2) ++ [branch, call] := rfl
    rw [shape, trace_append, prepEq]
    change trace (dispatch.take 2) copied ++ (instructionObservation branch prepared ::
      trace [call] (execInstWithSvc noSyscalls branch prepared)) = _
    rw [show execInstWithSvc noSyscalls branch prepared = selected from branchEffect]
    rfl
  have obs : trace (dispatch ++ [call]) copied = selectorTrace copied.pc (stackInputAddress s) sha keccak (selector s) := by
    have alg : (if copied.readReg64 .x20 = 0#64 then sha else keccak) = target := by
      simp only [args.selector, target, digestTarget]
    have evaluated := observed_selector copied sha keccak
    rw [alg, args.selector, args.sp] at evaluated
    exact evaluated
  rw [← obs, sameObs]
  exact observed_append argumentsPath (observed_append branchSteps callSteps)

end Discv5.Hash.ARM64
