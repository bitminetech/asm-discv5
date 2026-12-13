import ImportedProofs.Secp256k1LiftX.ARM64.PublicReturn
import Proofs.ARM64.ImportedStackBound
import Proofs.AES128CTR.ARM64TraceFrames

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (saveCode)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldCode)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

private def additionalSteady : Instr → Bool
  | .dataProc2 _ _ rd _ _ | .dataProc3 _ _ rd _ _ _ | .addSubCarry _ _ rd _ _ |
    .condSelect _ _ rd _ _ _ => decide (rd ≠ .sp)
  | .bl .. | .tbz .. => true
  | _ => false

private def steady (op : Instr) : Bool := stackPreservingInstruction op || additionalSteady op

private theorem steady_sp (op : Instr) (s : State) (checked : steady op = true) :
    (execute op s).sp = s.sp := by
  simp only [steady, Bool.or_eq_true] at checked
  rcases checked with base | extra
  · exact stack_preserving_sp op s base
  cases op <;> simp only [additionalSteady, Bool.false_eq_true, decide_eq_true_eq] at extra
  all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry, Arm64.execCondSelect,
    Arm64.execDataProc2, Arm64.execDataProc3]
  all_goals repeat' split
  all_goals simp_all

private theorem steady_run (code : List Instr) (s : State) (checked : code.all steady = true) :
    (runDecoded code s).sp = s.sp ∧
      ∀ e ∈ decodedEvents code s, e.sp = s.sp ∧ e.nextSP = s.sp := by
  induction code generalizing s with
  | nil => simp [runDecoded, decodedEvents]
  | cons op code ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have next := steady_sp op s checked.1
    obtain ⟨sp, trace⟩ := ih (execute op s) checked.2
    refine ⟨sp.trans next, ?_⟩
    intro observation seen
    rcases List.mem_cons.mp seen with hit | later
    · subst observation
      exact ⟨rfl, next⟩
    · obtain ⟨before, after⟩ := trace _ later
      exact ⟨before.trans next, after.trans next⟩

def StackWindow (top : Word) (events : List InstructionObservation) : Prop :=
  ∀ e ∈ events, ∀ sp ∈ [e.sp, e.nextSP], ∃ offset : Nat,
    offset ≤ 448 ∧ offset % 16 = 0 ∧ sp = top - BitVec.ofNat 64 offset

theorem StackWindow.append {top : Word} {a b : List InstructionObservation}
    (left : StackWindow top a) (right : StackWindow top b) : StackWindow top (a ++ b) := by
  intro e present
  exact (List.mem_append.mp present).elim (left e) (right e)

private theorem steady_window (code : List Instr) (s : State) (checked : code.all steady = true)
    {top : Word} {offset : Nat} (position : s.sp = top - BitVec.ofNat 64 offset)
    (inside : offset ≤ 448) (aligned : offset % 16 = 0) :
    StackWindow top (decodedEvents code s) := by
  intro e member p endpoint
  obtain ⟨before, after⟩ := (steady_run code s checked).2 e member
  refine ⟨offset, inside, aligned, ?_⟩
  simp only [before, after, List.mem_cons, List.not_mem_nil, or_false, or_self] at endpoint
  exact endpoint.trans position

open Crypto.AES128CTR.ARM64 (ctrFrameEnterEvents ctrFrameLeaveEvents ctr_frame_enter_events ctr_frame_leave_events)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave run_append)

private theorem paired_endpoints {top : Word} {events : List InstructionObservation} (allowed : List Word)
    (ends : ∀ x ∈ events.map (fun e => (e.sp, e.nextSP)), x.1 ∈ allowed ∧ x.2 ∈ allowed)
    (positions : ∀ sp ∈ allowed, ∃ offset : Nat,
      offset ≤ 448 ∧ offset % 16 = 0 ∧ sp = top - BitVec.ofNat 64 offset) :
    StackWindow top events := by
  intro e hit sp endpoint
  have known := ends _ (List.mem_map.mpr ⟨e, hit, rfl⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at endpoint
  rcases endpoint with h | h <;> subst sp
  · exact positions _ known.1
  · exact positions _ known.2

private theorem enter_endpoints (pc sp : Word) (locals : BitVec 12) :
    ∀ x ∈ (ctrFrameEnterEvents pc sp locals).map (fun e => (e.sp, e.nextSP)),
      x.1 ∈ [sp, sp - 96#64, sp - 96#64 - locals.zeroExtend 64] ∧
      x.2 ∈ [sp, sp - 96#64, sp - 96#64 - locals.zeroExtend 64] := by
  intro x hit
  let mid := sp - 96#64
  change x ∈ [(sp, mid), (mid, mid), (mid, mid), (mid, mid), (mid, mid), (mid, mid), (mid, mid),
    (mid, mid - locals.zeroExtend 64)] at hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with a | a | a | a | a | a | a | a <;> subst x <;> simp [mid]

private theorem leave_endpoints (pc sp link : Word) (locals : BitVec 12) :
    ∀ x ∈ (ctrFrameLeaveEvents pc sp link locals).map (fun e => (e.sp, e.nextSP)),
      x.1 ∈ [sp, sp + locals.zeroExtend 64, sp + locals.zeroExtend 64 + 96#64] ∧
      x.2 ∈ [sp, sp + locals.zeroExtend 64, sp + locals.zeroExtend 64 + 96#64] := by
  intro x hit
  let mid := sp + locals.zeroExtend 64
  let high := mid + 96#64
  change x ∈ [(sp, mid), (mid, mid), (mid, mid), (mid, mid), (mid, mid), (mid, mid),
    (mid, high), (high, high)] at hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with a | a | a | a | a | a | a | a <;> subst x <;> simp [mid, high]

private theorem enter_window {s : State} (locals : BitVec 12) (grants : SaveAccess s)
    {top : Word} {offset : Nat} (position : s.sp = top - BitVec.ofNat 64 offset)
    (within : offset + 96 + locals.toNat ≤ 448)
    (aligned : offset % 16 = 0) (alignedLocal : locals.toNat % 16 = 0) :
    StackWindow top (decodedEvents (callerEnter locals) s) := by
  rw [ctr_frame_enter_events _ _ grants.aligned grants.frameAligned grants.saved]
  apply paired_endpoints _ (enter_endpoints s.pc s.sp locals)
  intro sp hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with eq | eq | eq
  · exact ⟨offset, by omega, aligned, eq.trans position⟩
  · refine ⟨offset + 96, by omega, by omega, ?_⟩
    rw [eq, position, BitVec.ofNat_add]
    bv_omega
  · refine ⟨offset + 96 + locals.toNat, within, by omega, ?_⟩
    rw [eq, position, BitVec.ofNat_add, BitVec.ofNat_add]
    rw [show BitVec.ofNat 64 locals.toNat = locals.zeroExtend 64 by bv_omega]
    bv_omega

private theorem leave_window {s : State} (locals : BitVec 12)
    (alignment : (((s.sp + locals.zeroExtend 64) &&& 15#64) == 0#64) = true)
    (reads : ∀ i : Fin 12, s.mem.canRead
      (s.sp + locals.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    {top : Word} {offset : Nat} (position : s.sp = top - BitVec.ofNat 64 (offset + 96 + locals.toNat))
    (within : offset + 96 + locals.toNat ≤ 448)
    (aligned : offset % 16 = 0) (alignedLocal : locals.toNat % 16 = 0) :
    StackWindow top (decodedEvents (callerLeave locals) s) := by
  let link := s.mem.read64 (s.sp + locals.zeroExtend 64 + 8#64)
  rw [ctr_frame_leave_events s locals link alignment reads rfl]
  apply paired_endpoints _ (leave_endpoints s.pc s.sp link locals)
  intro sp hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with eq | eq | eq
  · exact ⟨offset + 96 + locals.toNat, within, by omega, eq.trans position⟩
  · refine ⟨offset + 96, by omega, by omega, ?_⟩
    rw [eq, position, BitVec.ofNat_add, BitVec.ofNat_add]
    rw [show BitVec.ofNat 64 locals.toNat = locals.zeroExtend 64 by bv_omega]
    bv_omega
  · refine ⟨offset, by omega, aligned, ?_⟩
    rw [eq, position, BitVec.ofNat_add, BitVec.ofNat_add]
    rw [show BitVec.ofNat 64 locals.toNat = locals.zeroExtend 64 by bv_omega]
    bv_omega

namespace PowerStack

open Crypto.P256.ModPow.ARM64
open Crypto.HMACSHA256 (stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)

private theorem mul_steady : Crypto.P256.ModMul.ARM64.code.all steady = true := by decide +kernel

private theorem head_steady (site : ProductSite) :
    (prepare site.rightOffset ++ [site.instruction]).all steady = true := by
  cases site <;> decide +kernel

private theorem child_stack (site : ProductSite) (s : State) : (site.callee s).sp = s.sp := by
  have run := (steady_run (prepare site.rightOffset ++ [site.instruction]) s (head_steady site)).1
  rw [run_append] at run
  exact run

private theorem product_stack (site : ProductSite) (s : State) : (site.result s).sp = s.sp :=
  (steady_run _ _ mul_steady).1.trans (child_stack site s)

private theorem product_window (site : ProductSite) (s : State) {top : Word}
    (position : s.sp = top - 448#64) : StackWindow top (site.trace s) :=
  (steady_window _ s (head_steady site) (offset := 448) position (by decide) (by decide)).append
    (steady_window _ (site.callee s) mul_steady (offset := 448)
      ((child_stack site s).trans position) (by decide) (by decide))

private theorem gate_steady : (examineBit ++ [skip]).all steady = true := by decide +kernel

private theorem branch_stack (s : State) : (branch s).sp = s.sp := by
  have run := (steady_run (examineBit ++ [skip]) s gate_steady).1
  rw [run_append] at run
  exact run

private theorem products_stack (s : State) : (products s).sp = s.sp := by
  unfold products
  dsimp only
  split
  · exact (product_stack .multiply _).trans ((branch_stack _).trans (product_stack .square s))
  · exact (branch_stack _).trans (product_stack .square s)

private theorem latch_steady : latch.all steady = true := by decide +kernel

private theorem cycle_window (s : State) {top : Word} (position : s.sp = top - 448#64) :
    StackWindow top (cycleTrace s) := by
  let square := ProductSite.square.result s
  have sqPos : square.sp = top - 448#64 := (product_stack .square s).trans position
  have gate := steady_window _ square gate_steady (offset := 448) sqPos (by decide) (by decide)
  have later : StackWindow top (if branchTaken square then ProductSite.multiply.trace (branch square) else []) := by
    split
    · exact product_window .multiply _ ((branch_stack _).trans sqPos)
    · simp [StackWindow]
  exact (((product_window .square s position).append gate).append later).append
    (steady_window _ (products s) latch_steady (offset := 448)
      ((products_stack s).trans position) (by decide) (by decide))

private theorem loop_window (n : Nat) (s : State) {top : Word} (position : s.sp = top - 448#64) :
    StackWindow top (loopTrace n s) := by
  induction n generalizing s with
  | zero => simp [loopTrace, StackWindow]
  | succ n ih =>
    have next : (cycle s).sp = top - 448#64 :=
      (steady_run latch (products s) latch_steady).1.trans ((products_stack s).trans position)
    exact (cycle_window s position).append (ih _ next)

private def entryTail := enter.drop 8
private theorem entry_shape : enter = callerEnter 64 ++ entryTail := rfl
private theorem entry_tail_steady : entryTail.all steady = true := by decide +kernel

attribute [local irreducible] Invocation.loopStart Invocation.loopEnd Invocation.trace

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
theorem invocation_window {base top : Word} (c : Invocation base)
    (space : c.cpu.sp = top - 288#64) : StackWindow top c.trace := by
  have openAccess : SaveAccess c.cpu := by
    refine ⟨?_, ?_, c.savedWrites⟩
    · change (c.cpu.sp &&& 15#64 == 0#64) = true
      rw [mask_aligned _ c.stackAlignment]
      rfl
    · exact mask_aligned _ (stackRegion_aligned c.cpu.sp 96 c.stackAlignment (by decide)
        (by have := c.stackSize; omega))
  have spStart : c.loopStart.sp = top - 448#64 := by
    rw [c.initialized.initialized.stack, c.open_frame.stack, space]
    bv_omega
  have spEnd : c.loopEnd.sp = top - 448#64 := by
    rw [c.loop_stack, space]
    bv_omega
  have head := enter_window 64 openAccess (offset := 288) space (by decide) (by decide) (by decide)
  have midSP : (runDecoded (callerEnter 64) c.cpu).sp = top - 448#64 := by
    have flat := c.entered_exact
    rw [entry_shape, run_append] at flat
    have kept := (steady_run entryTail (runDecoded (callerEnter 64) c.cpu) entry_tail_steady).1
    exact kept.symm.trans ((congrArg State.sp flat).trans spStart)
  have bodyHead := head.append
    (steady_window _ _ entry_tail_steady (offset := 448) midSP (by decide) (by decide))
  have copySteady : outputCopy.all steady = true := by decide +kernel
  let copied := runDecoded outputCopy c.loopEnd
  have copiedSP : copied.sp = top - 448#64 := (steady_run _ _ copySteady).1.trans spEnd
  have sameSP : copied.sp = c.loopEnd.sp := (steady_run _ _ copySteady).1
  have copiedData : copied.mem = writeLimbs c.loopEnd.mem (c.loopEnd.readReg64 .x19)
      (readLimbs c.loopEnd.mem (c.loopEnd.sp + 32#64)) :=
    by
      have copy := copy_effect c.loopEnd .x19 .sp 0 32 (by decide)
        (by simpa using c.loop_result.ready.accReads) (by simpa using c.resultWritable)
      have memory := copy.memory
      rw [show (0 : BitVec 12).zeroExtend 64 = 0#64 from rfl, BitVec.add_zero] at memory
      exact memory
  have returned := leave_window 64 (s := copied) (top := top) (offset := 288) (by
      change (copied.sp + 64#64 &&& 15#64 == 0#64) = true
      rw [sameSP, c.restoreAligned]
      rfl) (by
      intro i
      change copied.mem.canRead (copied.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [copiedData, sameSP]
      exact writeWords_canRead _ _ _ _ _ _ (c.restoreReadable i))
    copiedSP (by decide) (by decide) (by decide)
  have tailShape : leave = outputCopy ++ callerLeave 64 := rfl
  rw [Invocation.trace, entry_shape, tailShape, decodedEvents_append _ _ c.cpu,
    decodedEvents_append _ _ c.loopEnd]
  exact (bodyHead.append (loop_window 256 c.loopStart spStart)).append
    ((steady_window _ _ copySteady (offset := 448) spEnd (by decide) (by decide)).append returned)

end PowerStack

private theorem working_window (code : List Instr) (s : State) (checked : code.all steady = true)
    {top : Word} (position : s.sp = top - 288#64) : StackWindow top (decodedEvents code s) :=
  steady_window code s checked (offset := 288) position (by decide) (by decide)

private theorem call_window (site : Call) (s : State) {top : Word} (position : s.sp = top - 288#64) :
    StackWindow top (site.headEvents s) := by
  have checked : (site.setup ++ [site.op]).all steady = true := by cases site <;> decide +kernel
  have events : site.headEvents s = decodedEvents (site.setup ++ [site.op]) s := by
    rw [decodedEvents_append]
    rfl
  rw [events]
  exact working_window _ s checked position

private theorem field_window (site : Call) (op : FieldOp) (s : State) {top : Word}
    (position : s.sp = top - 288#64) : StackWindow top (site.fieldEvents op s) := by
  have child : (fieldCode op).all steady = true := by cases op <;> decide +kernel
  have setupSteady : site.setup.all steady = true := by cases site <;> decide +kernel
  have opSteady : steady site.op = true := by cases site <;> decide +kernel
  have childPos := (steady_sp site.op (site.setupState s) opSteady).trans
    ((steady_run site.setup s setupSteady).1.trans position)
  exact (call_window site s position).append (working_window _ (site.enteredState s) child childPos)

private def tagTail := setup.drop 1 ++ testTag
private theorem tag_shape : Block.tag.ops = callerEnter 192 ++ tagTail := by decide +kernel
private theorem tag_tail_steady : tagTail.all steady = true := by decide +kernel

theorem tag_window {s : State} (entry : PrefixEntry s) : StackWindow s.sp (decodedEvents Block.tag.ops s) := by
  have pos := (tag_outcome s entry).stack
  rw [afterTag, tag_shape, run_append] at pos
  have after := (steady_run tagTail _ tag_tail_steady).1.symm.trans pos
  rw [tag_shape, decodedEvents_append]
  exact (enter_window 192 entry.stackWrites (offset := 0) (BitVec.sub_zero _).symm
    (by decide) (by decide) (by decide)).append (working_window _ _ tag_tail_steady after)

theorem exit_window {s : State} {top : Word} (access : ExitAccess s) (position : s.sp = top - 288#64) :
    StackWindow top (decodedEvents Block.leave.ops s) := by
  rw [show Block.leave.ops = callerLeave 192 by decide +kernel]
  exact leave_window 192 (by change ((s.sp + 192#64) &&& 15#64 == 0#64) = true; rw [access.aligned]; rfl)
    access.readable (offset := 0) position (by decide) (by decide) (by decide)

private theorem coordinate_steady : Block.coordinate.ops.all steady = true := by decide +kernel

private theorem root_steady : Block.checkRoot.ops.all steady = true := by decide +kernel

private theorem radicand_window {s : State} (path : CheckedTrace s) :
    StackWindow s.sp (radicandEvents (readyToEncode s)) := by
  let stages := path.radicandStages
  exact (((field_window .encodeX .mul _ path.opened.sp).append
    (field_window .squareX .mul _ stages.encoded.resource.registers.stack)).append
    (field_window .cubeX .mul _ stages.squared.resource.registers.stack)).append
    (field_window .addSeven .add _ stages.cubed.resource.registers.stack)

set_option maxHeartbeats 4500000 in
theorem checked_window {s : State} (entry : LiftEntry s) (path : CheckedTrace s) :
    StackWindow s.sp path.events := by
  have tagSP := (tag_outcome s entry.entryGeometry.prefix).stack
  have coordinateSP := (steady_run _ (afterTag s) coordinate_steady).1.trans tagSP
  have store : LocalStore.coordinate.setup.all steady = true := by decide +kernel
  have powerSP : path.power.cpu.sp = s.sp - 288#64 := by
    have cpu := congrArg State.sp path.powerCPU
    exact cpu.trans ((Call.squareRoot.entered path.rhsState s.pc path.radicand.pc).stack.trans
      path.radicand.resources.registers.stack)
  exact (((((tag_window entry.entryGeometry.prefix).append
    (working_window _ _ coordinate_steady tagSP)).append
    (working_window _ _ store coordinateSP)).append (radicand_window path)).append
    ((call_window .squareRoot _ path.radicand.resources.registers.stack).append
      (PowerStack.invocation_window path.power powerSP))).append
    (field_window .squareY .mul _ path.powered.fields.registers.stack)

set_option maxHeartbeats 4500000 in
theorem accepted_window {s : State} (entry : LiftEntry s) (path : AcceptedTrace s) :
    StackWindow s.sp path.events := by
  let gate := path.bodyTrace.output
  have rootSP := path.body.saves.stack
  have gateSP := path.body.gate.stack.trans rootSP
  have oneSteady : LocalStore.one.setup.all steady = true := by decide +kernel
  have paritySteady : (readParity ++ [parityTest]).all steady = true := by decide +kernel
  have parity : StackWindow s.sp (parityEvents gate) := by
    unfold parityEvents
    have events : decodedEvents (readParity ++ [parityTest]) (decodedParity gate) =
        decodedEvents readParity (decodedParity gate) ++
          [instructionObservation parityTest (runDecoded readParity (decodedParity gate))] := by
      rw [decodedEvents_append]
      rfl
    rw [← events]
    exact (((working_window _ _ root_steady rootSP).append (working_window _ _ oneSteady gateSP)).append
      (field_window .decodeY .mul _ path.parityStages.stored.fields.registers.stack)).append
      (working_window _ _ paritySteady path.parityStages.decoded.resource.registers.stack)
  have sign : StackWindow s.sp (signEvents s (afterParity (decodedParity gate))) := by
    by_cases matched : matchingParity s
    · simp [signEvents, if_pos matched, StackWindow]
    · simp only [signEvents, if_neg matched]
      have checked : LocalStore.zero.setup.all steady = true := by decide +kernel
      exact (working_window _ _ checked path.parity.fields.registers.stack).append
        (field_window .negateY .sub _ (path.signStages.zeroed matched).fields.registers.stack)
  have publish : Block.publish.ops.all steady = true := by decide +kernel
  exact (((checked_window entry path.bodyTrace).append parity).append sign).append
    ((working_window _ _ publish path.corrected.fields.registers.stack).append
      (exit_window path.final.exitAccess (path.final.published.stack.trans path.corrected.fields.registers.stack)))

theorem coordinate_window {s : State} {top : Word} (position : s.sp = top - 288#64) :
    StackWindow top (decodedEvents Block.coordinate.ops s) :=
  working_window _ s coordinate_steady position

theorem square_check_window {s : State} {top : Word} (position : s.sp = top - 288#64) :
    StackWindow top (decodedEvents Block.checkRoot.ops s) :=
  working_window _ s root_steady position

end Discv5.Imported.Secp256k1LiftX.ARM64
