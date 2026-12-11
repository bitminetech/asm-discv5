import ImportedProofs.Discv5ReseedARM64.WrapperSafety

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def observeDecoded : List Instr → State → List InstructionObservation
  | [], _ => []
  | instr :: rest, s =>
      instructionObservation instr s :: observeDecoded rest (execInstWithSvc noSyscalls instr s)

theorem observed_decoded (words : List (BitVec 32)) (instructions : List Instr) (s : State)
    (decoded : words.mapM decode = some instructions) :
    runWordsObserved words s = some (runDecoded instructions s, observeDecoded instructions s) := by
  induction words generalizing instructions s with
  | nil =>
    have same : [] = instructions := Option.some.inj decoded
    subst instructions
    rfl
  | cons w ws ih =>
    cases headEq : decode w with
    | none => simp [List.mapM_cons, headEq] at decoded
    | some instr =>
      cases tailEq : ws.mapM decode with
      | none => simp [List.mapM_cons, headEq, tailEq] at decoded
      | some rest =>
        have same : instr :: rest = instructions := by
          simpa only [List.mapM_cons, headEq, Bind.bind, Option.bind, tailEq, pure, Pure.pure, Option.some.injEq] using decoded
        subst instructions
        simp only [runWordsObserved, headEq, Bind.bind, Option.bind, ih rest _ tailEq, pure, Pure.pure,
          runDecoded, observeDecoded]

theorem observe_appended (left right : List Instr) (s : State) :
    observeDecoded (left ++ right) s = observeDecoded left s ++ observeDecoded right (runDecoded left s) := by
  induction left generalizing s with
  | nil => rfl
  | cons _ _ ih => simp [observeDecoded, runDecoded, ih]

def observation (pc nextPC stack nextStack : Word) (accesses : List DataAccess := []) : InstructionObservation :=
  ⟨pc, nextPC, stack, nextStack, accesses⟩

def linear (pc stack : Word) (accesses : List DataAccess := []) : InstructionObservation :=
  observation pc (pc + 4#64) stack stack accesses

def pairAccess (write : Bool) (p : Word) : List DataAccess :=
  [⟨write, p, 8⟩, ⟨write, p + 8#64, 8⟩]

theorem observed_pair (s : State) (source : BitVec 5) (sourceOffset destOffset : Word)
    (aligned : s.spAligned = true)
    (read0 : s.mem.canRead (s.readReg64 (.gpr source) + sourceOffset) 8 = true)
    (read1 : s.mem.canRead (s.readReg64 (.gpr source) + sourceOffset + 8#64) 8 = true)
    (write0 : s.mem.canWrite (s.sp + destOffset) 8 = true)
    (write1 : s.mem.canWrite (s.sp + destOffset + 8#64) 8 = true) :
    observeDecoded (copyPair source sourceOffset destOffset) s =
      [linear s.pc s.sp (pairAccess false (s.readReg64 (.gpr source) + sourceOffset)),
        linear (s.pc + 4#64) s.sp (pairAccess true (s.sp + destOffset))] := by
  rw [BitVec.add_assoc] at read1 write1
  simp (config := { decide := true }) [copyPair, observeDecoded, instructionObservation, dataAccesses,
    observation, linear, pairAccess, execInstWithSvc, execLdp, execStp, State.writeReg,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, aligned, read0, read1, write0, write1, BitVec.add_assoc]

theorem observed_header_field (s : State) (value : BitVec 16) (offset : Word)
    (aligned : s.spAligned = true) (writable : s.mem.canWrite (s.sp + offset) 8 = true) :
    observeDecoded (writeHeaderField value offset) s =
      [linear s.pc s.sp, linear (s.pc + 4#64) s.sp [⟨true, s.sp + offset, 8⟩]] := by
  simp (config := { decide := true }) [writeHeaderField, observeDecoded, instructionObservation,
    dataAccesses, observation, linear, execInstWithSvc, execMoveWide, execStr, State.writeReg,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.writeSized, aligned, writable]

private theorem trace_aligned_setMem (s : State) (m : Memory) :
    (s.setMem m).spAligned = s.spAligned := rfl

private theorem trace_aligned_stack (s : State) (sp : Word) :
    (s.writeReg64 .sp sp).spAligned = ((sp &&& 15#64) == 0#64) := rfl

def saveTrace (pc stack frame : Word) : List InstructionObservation :=
  let saved := stack - frame
  [observation pc (pc + 4#64) stack saved (pairAccess true saved),
    linear (pc + 4#64) saved,
    linear (pc + 8#64) saved (pairAccess true (saved + 16#64)),
    linear (pc + 12#64) saved (pairAccess true (saved + 32#64)),
    linear (pc + 16#64) saved (pairAccess true (saved + 48#64)),
    linear (pc + 20#64) saved (pairAccess true (saved + 64#64)),
    linear (pc + 24#64) saved (pairAccess true (saved + 80#64))]

set_option linter.unusedSimpArgs false in
theorem observed_save (s : State) (frame : Word)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - frame) &&& 15#64 = 0#64)
    (canWrite : ∀ i : Fin 12, s.mem.canWrite (s.sp - frame + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    observeDecoded (saveCode frame) s = saveTrace s.pc s.sp frame := by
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
  simp (config := { decide := true, maxDischargeDepth := 64 }) [saveCode, observeDecoded, instructionObservation, dataAccesses, observation, linear, pairAccess,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.writeSized,
    aligned, frameAligned, trace_aligned_stack, trace_aligned_setMem, BitVec.add_assoc, BitVec.sub_eq_add_neg,
    addWithCarry64_add, Arm64.Reg.x29, Arm64.Reg.lr, Arm64.Reg.x19, Arm64.Reg.x20,
    Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26,
    Arm64.Reg.x27, Arm64.Reg.x28, saveTrace,
    w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11]
def allocateTrace (pc stack : Word) : List InstructionObservation :=
  [observation pc (pc + 4#64) stack (stack - 96#64), linear (pc + 4#64) (stack - 96#64)]

theorem observed_allocate (s : State) : observeDecoded allocateCode s = allocateTrace s.pc s.sp := by
  simp [allocateCode, observeDecoded, instructionObservation, observation, linear, dataAccesses,
    allocateTrace, execInstWithSvc, execAddSubImm, execLogicalShift, State.readReg, State.writeReg,
    evalAddSub, evalLogical, shiftVal, shift64]
  change (AddWithCarry64 s.sp (~~~ (96#64)) true).1 = _
  exact addWithCarry64_sub s.sp 96#64

def headerTrace (pc stack : Word) : List InstructionObservation :=
  [linear pc stack, linear (pc + 4#64) stack [⟨true, stack, 8⟩],
    linear (pc + 8#64) stack, linear (pc + 12#64) stack [⟨true, stack + 8#64, 8⟩],
    linear (pc + 16#64) stack, linear (pc + 20#64) stack [⟨true, stack + 16#64, 8⟩]]

theorem observed_header (s : State) (access : PayloadAccess s) :
    observeDecoded (writeHeaderField 88 0 ++ writeHeaderField 24 8 ++ writeHeaderField 64 16) s =
      headerTrace s.pc s.sp := by
  have w0 := access.write ⟨0, by decide⟩
  change s.mem.canWrite (s.sp + 0#64) 8 = true at w0
  rw [BitVec.add_zero] at w0
  have w1 : s.mem.canWrite (s.sp + 8#64) 8 = true := access.write ⟨1, by decide⟩
  have w2 : s.mem.canWrite (s.sp + 16#64) 8 = true := access.write ⟨2, by decide⟩
  have mask : (s.sp &&& 15#64) == 0#64 := access.aligned
  simp (config := { decide := true }) [writeHeaderField, observeDecoded, instructionObservation,
    dataAccesses, observation, linear, headerTrace, execInstWithSvc, execMoveWide, execStr,
    State.writeReg, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Memory.writeSized, State.spAligned, mask, w0, w1, w2, BitVec.add_assoc]

theorem observed_arguments (s : State) :
    observeDecoded argumentCode s = [linear s.pc s.sp, linear (s.pc + 4#64) s.sp] := by
  simp (config := { decide := true }) [argumentCode, observeDecoded, instructionObservation, observation,
    linear, dataAccesses, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg, evalAddSub,
    addWithCarry64_add, Reg.x0, Reg.x1]

theorem Staged.observed_copyPair {s t : State} {n : Nat} (stage : Staged s t n) (access : PayloadAccess s)
    (min : 3 ≤ n) (max : n + 2 ≤ 11) (reg : BitVec 5) (off : Word)
    (first : t.readReg64 (.gpr reg) + off = sourceWordAddress s n)
    (second : t.readReg64 (.gpr reg) + off + 8#64 = sourceWordAddress s (n + 1)) :
    let pc := s.pc + BitVec.ofNat 64 (4 * (n + 3))
    observeDecoded (Discv5.Reseed.ARM64.copyPair reg off (BitVec.ofNat 64 (8 * n))) t =
      [linear pc s.sp (pairAccess false (sourceWordAddress s n)),
        linear (pc + 4#64) s.sp (pairAccess true (s.sp + BitVec.ofNat 64 (8 * n)))] := by
  have a : t.spAligned = true := by
    change ((t.sp &&& 15#64) == 0#64) = true
    rw [stage.stack]
    exact access.aligned
  have r0 : t.mem.canRead (sourceWordAddress s n) 8 = true := by
    rw [stage.mem]
    exact writeWords_canRead _ _ _ _ _ _ (access.read n min (by omega))
  have r1 : t.mem.canRead (sourceWordAddress s (n + 1)) 8 = true := by
    rw [stage.mem]
    exact writeWords_canRead _ _ _ _ _ _ (access.read (n + 1) (by omega) (by omega))
  have w0 : t.mem.canWrite (t.sp + BitVec.ofNat 64 (8 * n)) 8 = true := by
    rw [stage.mem, writeWords_canWrite, stage.stack]
    exact access.write ⟨n, by omega⟩
  have step : BitVec.ofNat 64 (8 * n) + 8#64 = BitVec.ofNat 64 (8 * (n + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  have w1 : t.mem.canWrite (t.sp + BitVec.ofNat 64 (8 * n) + 8#64) 8 = true := by
    rw [BitVec.add_assoc, step, stage.mem, writeWords_canWrite, stage.stack]
    exact access.write ⟨n + 1, by omega⟩
  rw [observed_pair _ _ _ _ a (first ▸ r0) (second ▸ r1) w0 w1]
  rw [first, stage.pc, stage.stack]

def payloadTrace (pc stack key entropy : Word) : List InstructionObservation :=
  [linear (pc + 24#64) stack (pairAccess false (key + 112#64)),
    linear (pc + 28#64) stack (pairAccess true (stack + 24#64)),
    linear (pc + 32#64) stack (pairAccess false (key + 128#64)),
    linear (pc + 36#64) stack (pairAccess true (stack + 40#64)),
    linear (pc + 40#64) stack (pairAccess false entropy),
    linear (pc + 44#64) stack (pairAccess true (stack + 56#64)),
    linear (pc + 48#64) stack (pairAccess false (entropy + 16#64)),
    linear (pc + 52#64) stack (pairAccess true (stack + 72#64))]

theorem observed_payload (s : State) (access : PayloadAccess s) :
    observeDecoded (copyPair 19 112 24 ++ copyPair 19 128 40 ++ copyPair 1 0 56 ++ copyPair 1 16 72)
      (withHeader s) = payloadTrace s.pc s.sp (s.readReg64 .x19) (s.readReg64 .x1) := by
  let t := withHeader s
  have h0 : Staged s t 3 := staged_header s
  let u := runDecoded (copyPair 19 112 24) t
  have h1 : Staged s u 5 := h0.copyPair access (by decide) (by decide) 19 112
    (by change t.readReg64 .x19 + 112#64 = _; rw [h0.keyPtr]; rfl)
    (by change t.readReg64 .x19 + 112#64 + 8#64 = _; rw [h0.keyPtr, BitVec.add_assoc]; rfl)
  let v := runDecoded (copyPair 19 128 40) u
  have h2 : Staged s v 7 := h1.copyPair access (by decide) (by decide) 19 128
    (by change u.readReg64 .x19 + 128#64 = _; rw [h1.keyPtr]; rfl)
    (by change u.readReg64 .x19 + 128#64 + 8#64 = _; rw [h1.keyPtr, BitVec.add_assoc]; rfl)
  let w := runDecoded (copyPair 1 0 56) v
  have h3 : Staged s w 9 := h2.copyPair access (by decide) (by decide) 1 0
    (by change v.readReg64 .x1 + 0#64 = _; rw [h2.entropyPtr]; rfl)
    (by change v.readReg64 .x1 + 0#64 + 8#64 = _; rw [h2.entropyPtr, BitVec.add_assoc]; rfl)
  have pair0 := h0.observed_copyPair access (by decide) (by decide) 19 112
    (by change t.readReg64 .x19 + 112#64 = _; rw [h0.keyPtr]; rfl)
    (by change t.readReg64 .x19 + 112#64 + 8#64 = _; rw [h0.keyPtr, BitVec.add_assoc]; rfl)
  have pair1 := h1.observed_copyPair access (by decide) (by decide) 19 128
    (by change u.readReg64 .x19 + 128#64 = _; rw [h1.keyPtr]; rfl)
    (by change u.readReg64 .x19 + 128#64 + 8#64 = _; rw [h1.keyPtr, BitVec.add_assoc]; rfl)
  have pair2 := h2.observed_copyPair access (by decide) (by decide) 1 0
    (by change v.readReg64 .x1 + 0#64 = _; rw [h2.entropyPtr]; rfl)
    (by change v.readReg64 .x1 + 0#64 + 8#64 = _; rw [h2.entropyPtr, BitVec.add_assoc]; rfl)
  have pair3 := h3.observed_copyPair access (by decide) (by decide) 1 16
    (by change w.readReg64 .x1 + 16#64 = _; rw [h3.entropyPtr]; rfl)
    (by change w.readReg64 .x1 + 16#64 + 8#64 = _; rw [h3.entropyPtr, BitVec.add_assoc]; rfl)
  simp only [observe_appended]
  change observeDecoded (copyPair 19 112 24) t ++
    (observeDecoded (copyPair 19 128 40) u ++
      (observeDecoded (copyPair 1 0 56) v ++ observeDecoded (copyPair 1 16 72) w)) = _
  simp only [show BitVec.ofNat 64 (8 * 3) = (24 : Word) from rfl] at pair0
  simp only [show BitVec.ofNat 64 (8 * 5) = (40 : Word) from rfl] at pair1
  simp only [show BitVec.ofNat 64 (8 * 7) = (56 : Word) from rfl] at pair2
  simp only [show BitVec.ofNat 64 (8 * 9) = (72 : Word) from rfl] at pair3
  rw [pair0, pair1, pair2, pair3]
  simp [payloadTrace, sourceWordAddress, BitVec.add_assoc]

def headerInstructions :=
  writeHeaderField 88 0 ++ writeHeaderField 24 8 ++ writeHeaderField 64 16

def copyInstructions :=
  copyPair 19 112 24 ++ copyPair 19 128 40 ++ copyPair 1 0 56 ++ copyPair 1 16 72

def prefixDecoded : List Instr :=
  saveCode 96#64 ++ (allocateCode ++ (headerInstructions ++ (copyInstructions ++ argumentCode)))

theorem prefix_decoded (branch : BitVec 32) :
    (prefixWords branch).mapM decode = some prefixDecoded := rfl

def entryTrace (base stack node entropy : Word) : List InstructionObservation :=
  let saved := stack - 96#64
  let scratch := stack - 192#64
  saveTrace base stack 96#64 ++ allocateTrace (base + 28#64) saved ++
    headerTrace (base + 36#64) scratch ++ payloadTrace (base + 36#64) scratch node entropy ++
    [linear (base + 92#64) scratch, linear (base + 96#64) scratch]

theorem exact_entry_trace {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) :
    runWordsObserved (prefixWords branch) s =
      some (atCall s, entryTrace base s.sp (s.readReg64 .x0) (s.readReg64 .x1)) := by
  have observed := observed_decoded (prefixWords branch) prefixDecoded s (prefix_decoded branch)
  have run := prefix_runs entry
  rw [runWords_decode, prefix_decoded, Option.map_some, Option.some.injEq] at run
  rw [observed, run]
  congr 2
  have access := payload_access entry
  have saved : runDecoded (saveCode 96#64) s = enteredState s 96#64 := by
    have raw := save_runs entry
    rwa [runWords_decode, save_prefix_decoded, Option.map_some, Option.some.injEq] at raw
  have allocated : runDecoded allocateCode (enteredState s 96#64) = beforeBody s := by
    have raw := run_allocate branch s
    rwa [runWords_decode, allocation_decode, Option.map_some, Option.some.injEq] at raw
  have headed : runDecoded headerInstructions (beforeBody s) = withHeader (beforeBody s) := by
    have w0 := access.write ⟨0, by decide⟩
    change (beforeBody s).mem.canWrite ((beforeBody s).sp + 0#64) 8 = true at w0
    rw [BitVec.add_zero] at w0
    have raw := run_header (beforeBody s) branch access.aligned w0
      (access.write ⟨1, by decide⟩) (access.write ⟨2, by decide⟩)
    rwa [runWords_decode, exact_header, Option.map_some, Option.some.injEq] at raw
  have carried : runDecoded copyInstructions (withHeader (beforeBody s)) = withPayload (beforeBody s) := rfl
  have stackFrame : ∀ i : Fin 12,
      s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := fun i =>
    write_subregion entry (len := 96) (by decide) (by decide) (by have := i.isLt; omega)
  have sameSave := observed_save s 96#64 (beq_iff_eq.mpr (sp_mask_of_mod s entry.spAligned))
    (aligned_stack_delta entry 96 (by decide) (by decide)) stackFrame
  have staged := payload_staged (beforeBody s) access
  have payloadPC : (withPayload (beforeBody s)).pc = base + 92#64 := by
    rw [staged.pc, beforeBody_pc, entry.pc, BitVec.add_assoc]
    rfl
  have headObs : observeDecoded headerInstructions (beforeBody s) =
      headerTrace (beforeBody s).pc (beforeBody s).sp := observed_header _ access
  have payloadObs : observeDecoded copyInstructions (withHeader (beforeBody s)) =
      payloadTrace (beforeBody s).pc (beforeBody s).sp ((beforeBody s).readReg64 .x19)
        ((beforeBody s).readReg64 .x1) := observed_payload _ access
  simp only [prefixDecoded, observe_appended, saved, allocated, headed, carried, sameSave,
    observed_allocate, headObs, payloadObs, observed_arguments, entryTrace]
  simp only [entry.pc, beforeBody_pc, beforeBody_sp, beforeBody_key, beforeBody_entropy, entropyAddress,
    staged.stack, payloadPC, enteredState, BitVec.add_assoc, List.append_assoc]
  rfl

theorem exact_link_trace {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) :
    runWordsObserved [branch] (atCall s) =
      some (childState s target, [observation (base + 100#64) target (privateSP s) (privateSP s)]) := by
  have same := observed_decoded [branch] [.bl (target - (base + 100#64))] (atCall s) (by
    simp [List.mapM_cons, entry.relocated.direct])
  obtain ⟨i, decoded, run⟩ := branch_step base target branch (atCall s) (call_pc entry) entry.relocated
  have inst : i = .bl (target - (base + 100#64)) := Option.some.inj (decoded.symm.trans entry.relocated.direct)
  subst i
  have sp : (atCall s).sp = privateSP s := (child_registers entry).1
  change execInstWithSvc noSyscalls (.bl (target - (base + 100#64))) (atCall s) = childState s target at run
  obtain ⟨childSP, _, _, _, childPC, _⟩ := child_registers entry
  simpa only [runDecoded, observeDecoded, instructionObservation, dataAccesses, run,
    call_pc entry, sp, childPC, childSP, observation] using same

def loadsTrace (pc stack frame : Word) : List InstructionObservation :=
  [linear pc stack (pairAccess false (stack + 80#64)),
    linear (pc + 4#64) stack (pairAccess false (stack + 64#64)),
    linear (pc + 8#64) stack (pairAccess false (stack + 48#64)),
    linear (pc + 12#64) stack (pairAccess false (stack + 32#64)),
    linear (pc + 16#64) stack (pairAccess false (stack + 16#64)),
    observation (pc + 20#64) (pc + 24#64) stack (stack + frame) (pairAccess false stack)]

set_option linter.unusedSimpArgs false in
theorem observed_loads (s : State) (frame : Word)
    (aligned : s.spAligned = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    observeDecoded (restoreCode frame) s = loadsTrace s.pc s.sp frame := by
  have r0 : s.mem.canRead s.sp 8 = true := by simpa using canRead ⟨0, by decide⟩
  have r1 : s.mem.canRead (s.sp + 8#64) 8 = true := canRead ⟨1, by decide⟩
  have r2 : s.mem.canRead (s.sp + 16#64) 8 = true := canRead ⟨2, by decide⟩
  have r3 : s.mem.canRead (s.sp + 24#64) 8 = true := canRead ⟨3, by decide⟩
  have r4 : s.mem.canRead (s.sp + 32#64) 8 = true := canRead ⟨4, by decide⟩
  have r5 : s.mem.canRead (s.sp + 40#64) 8 = true := canRead ⟨5, by decide⟩
  have r6 : s.mem.canRead (s.sp + 48#64) 8 = true := canRead ⟨6, by decide⟩
  have r7 : s.mem.canRead (s.sp + 56#64) 8 = true := canRead ⟨7, by decide⟩
  have r8 : s.mem.canRead (s.sp + 64#64) 8 = true := canRead ⟨8, by decide⟩
  have r9 : s.mem.canRead (s.sp + 72#64) 8 = true := canRead ⟨9, by decide⟩
  have r10 : s.mem.canRead (s.sp + 80#64) 8 = true := canRead ⟨10, by decide⟩
  have r11 : s.mem.canRead (s.sp + 88#64) 8 = true := canRead ⟨11, by decide⟩
  simp (config := { decide := true, maxDischargeDepth := 64 }) [restoreCode, observeDecoded, instructionObservation, dataAccesses, observation, linear, pairAccess, loadsTrace,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.State.writeReg,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, BitVec.add_assoc,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24,
    Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.x29, Arm64.Reg.lr,
    aligned, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11]
  try simp (config := { decide := true }) [Arm64.State.setPC, Arm64.State.advancePC, BitVec.add_assoc,
    Arm64.State.writeReg64, Arm64.RegFile.write]
def epilogueWords (branch : BitVec 32) : List (BitVec 32) := (words branch).toList.drop 26

def epilogueInstructions : List Instr := releaseInstruction :: (restoreCode 96#64 ++ [.ret .x30])

theorem epilogue_decoded (branch : BitVec 32) :
    (epilogueWords branch).mapM decode = some epilogueInstructions := by
  change (epilogueWords 0#32).mapM decode = some epilogueInstructions
  decide +kernel

def exitTrace (pc stack returnPC : Word) : List InstructionObservation :=
  let saved := stack + 96#64
  [observation pc (pc + 4#64) stack saved] ++ loadsTrace (pc + 4#64) saved 96#64 ++
    [observation (pc + 28#64) returnPC (stack + 192#64) (stack + 192#64)]

theorem exact_exit_trace (branch : BitVec 32) (s : State)
    (aligned : (releaseState s).spAligned = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead ((releaseState s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runWordsObserved (epilogueWords branch) s = some (returned s, exitTrace s.pc s.sp (returned s).pc) := by
  have traced := observed_decoded (epilogueWords branch) epilogueInstructions s (epilogue_decoded branch)
  have restore := return_code (releaseState s) 96#64 aligned canRead
  have loads := observed_loads (releaseState s) 96#64 aligned canRead
  have stateProof : runDecoded epilogueInstructions s = returned s := by
    simp only [epilogueInstructions, runDecoded, run_decoded_append, release_runs, restore]
    rfl
  rw [traced, stateProof]
  congr 2
  simp only [epilogueInstructions, observeDecoded, observe_appended, release_runs, loads, restore]
  have releasedPC : (releaseState s).pc = s.pc + 4#64 := rfl
  have releasedSP : (releaseState s).sp = s.sp + 96#64 := rfl
  have restoredPC : (restored s).pc = s.pc + 28#64 := by
    change s.pc + 4#64 + 24#64 = _
    rw [BitVec.add_assoc]
    rfl
  have restoredSP : (restored s).sp = s.sp + 192#64 := restored_sp s
  have link : (restored s).readReg64 .x30 = (returned s).pc := rfl
  simp only [instructionObservation, release_runs, dataAccesses, exitTrace, observation,
    releasedPC, releasedSP]
  change
    { pc := s.pc, nextPC := s.pc + 4#64, sp := s.sp, nextSP := s.sp + 96#64, accesses := [] } ::
      (loadsTrace (s.pc + 4#64) (s.sp + 96#64) 96#64 ++
        [⟨(restored s).pc, (returned s).pc, (restored s).sp, (restored s).sp, []⟩]) = _
  rw [restoredPC, restoredSP]
  rfl

theorem reseed_exit_trace {base target : Word} {branch : BitVec 32} {s after : State}
    {fpcr : BitVec 32} {observations : List InstructionObservation}
    (entry : Entry base target branch s)
    (called : Discv5.ARM64.SHA256.LinkedCall target (childState s target) (message s) 88 fpcr after observations) :
    runWordsObserved (epilogueWords branch) after =
      some (returned after, exitTrace (base + 104#64) (privateSP s) (s.readReg64 .x30)) := by
  have aligned : (releaseState after).spAligned = true := by
    change (((releaseState after).sp &&& 15#64) == 0#64) = true
    rw [released_stack entry called]
    exact beq_iff_eq.mpr (aligned_stack_delta entry 96 (by decide) (by decide))
  have pc := called.returnAddress.trans (child_registers entry).2.2.2.1
  have sp := called.abi.stack.trans (child_registers entry).1
  have returnPC : (returned after).pc = s.readReg64 .x30 := saved_word entry called ⟨1, by decide⟩
  simpa only [pc, sp, returnPC] using exact_exit_trace branch after aligned (saved_read entry called)

end Discv5.Reseed.ARM64
