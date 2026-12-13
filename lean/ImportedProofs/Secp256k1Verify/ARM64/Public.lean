import ImportedProofs.Secp256k1Verify.ARM64.Determinism
import ImportedProofs.Secp256k1Verify.ARM64.SignatureReturn
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.KzgFrFromBytes.ARMTracePrefix
import ImportedProofs.Secp256k1LiftX.ARM64.PublicReturn
import ImportedProofs.Secp256k1PointAffine.ARM64.Equal

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Discv5.MessageDecrypt.ARM64 (idle ChildBorrow)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode restoreCode
  enteredState enter_code save_code_events restore_code_events)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (PublicFlow operations fixedRegisters checkedFlow paired_flow
  address)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.Kzg.FrFromBytes.ARM64 (compareEvents)
open Crypto.P256.PointLoad.ARM64 (compareModulus compare_effect)
open Secp256k1LiftX.ARM64 (originalTag originalX)

structure WrapperPublic (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  source : s.readReg64 .x0 = t.readReg64 .x0
  hashPointer : s.readReg64 .x1 = t.readReg64 .x1
  signaturePointer : s.readReg64 .x2 = t.readReg64 .x2
  destination : s.readReg64 .x3 = t.readReg64 .x3
  link : s.readReg64 .lr = t.readReg64 .lr
  tag : inputTag s = inputTag t
  coordinate : inputX s = inputX t
  hash : inputHash s = inputHash t
  r : inputR s = inputR t
  sValue : inputS s = inputS t

theorem WrapperPublic.lift {s t : State} (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t) :
    Secp256k1LiftX.ARM64.WrapperPublic (liftState s) (liftState t) := by
  have left := hs.liftRegisters
  have right := ht.liftRegisters
  have sp : (liftState s).sp = (liftState t).sp := by rw [left.stack, right.stack, same.sp]
  refine ⟨?_, sp, left.output.trans (sp.trans right.output.symm), ?_, ?_, ?_, ?_⟩
  · rw [left.pc, right.pc, same.pc]
  · rw [left.input, right.input, same.source]
  · rw [left.lr, right.lr, same.pc]
  · exact BitVec.eq_of_toNat_eq (hs.liftTag.trans (same.tag.trans ht.liftTag.symm))
  · exact hs.liftCoordinate.trans (same.coordinate.trans ht.liftCoordinate.symm)

private def allocate : Arm64.Instr := .addSubImm .W64 .SUB .sp .sp 832 false
private def setupFlow : PublicFlow := fixedRegisters [] (setup.drop 1)
private theorem setup_split : setup = [allocate] ++ operations setupFlow := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem WrapperPublic.entry_events {s t : State} (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t) :
    decodedEvents entryCode s = decodedEvents entryCode t := by
  have gs := hs.saveAccess
  have gt := ht.saveAccess
  have es := enter_code _ _ gs.aligned gs.frameAligned gs.saved
  have et := enter_code _ _ gt.aligned gt.frameAligned gt.saved
  have ss := save_code_events _ _ gs.aligned gs.frameAligned gs.saved
  have st := save_code_events _ _ gt.aligned gt.frameAligned gt.saved
  have pc : (enteredState s 96#64).pc = (enteredState t 96#64).pc :=
    congrArg (fun p => p + 28#64) same.pc
  have sp : (enteredState s 96#64).sp = (enteredState t 96#64).sp :=
    congrArg (fun p => p - 96#64) same.sp
  have alloc := sp_immediate_observation_eq .SUB 832 false
    (enteredState s 96#64) (enteredState t 96#64) pc sp
  have transfer : PublicRegisters [] (execute allocate (enteredState s 96#64))
      (execute allocate (enteredState t 96#64)) :=
    ⟨congrArg InstructionObservation.nextPC alloc, congrArg InstructionObservation.nextSP alloc,
      fun _ held => (List.not_mem_nil held).elim⟩
  have running (u : State) (h : Entry u) :
      (runDecoded (operations setupFlow) (execute allocate (enteredState u 96#64))).status = .Running := by
    have grants := h.saveAccess
    rw [← enter_code _ _ grants.aligned grants.frameAligned grants.saved]
    change (runDecoded (operations setupFlow)
      (runDecoded [allocate] (runDecoded (saveCode 96#64) u))).status = .Running
    rw [← run_append, ← setup_split, ← run_append]
    exact (open_frame u h.saveAccess).live.trans h.live
  have tail := (paired_flow setupFlow transfer (fun h => by cases h)
    (by decide +kernel) (running s hs) (running t ht)).1
  change decodedEvents (operations setupFlow) (runDecoded [allocate] (enteredState s 96#64)) =
    decodedEvents (operations setupFlow) (runDecoded [allocate] (enteredState t 96#64)) at tail
  change decodedEvents (saveCode 96#64 ++ setup) s = decodedEvents (saveCode 96#64 ++ setup) t
  rw [decodedEvents_append _ _ s, decodedEvents_append _ _ t, es, et, ss, st, same.pc,
    same.sp, setup_split, decodedEvents_append _ _ (enteredState s 96#64),
    decodedEvents_append _ _ (enteredState t 96#64)]
  change _ ++ ([instructionObservation allocate (enteredState s 96#64)] ++ _) =
    _ ++ ([instructionObservation allocate (enteredState t 96#64)] ++ _)
  rw [show instructionObservation allocate (enteredState s 96#64) = _ from alloc, tail]
  rfl

theorem WrapperPublic.lift_entry_events {s t : State} (same : WrapperPublic s t)
    (hs : Entry s) (ht : Entry t) :
    decodedEvents entryCode s ++ [instructionObservation liftCall (runDecoded entryCode s)] =
      decodedEvents entryCode t ++ [instructionObservation liftCall (runDecoded entryCode t)] := by
  have a := open_frame s hs.saveAccess
  have b := open_frame t ht.saveAccess
  have pc : (runDecoded entryCode s).pc = (runDecoded entryCode t).pc := by rw [a.pc, b.pc, same.pc]
  have sp : (runDecoded entryCode s).sp = (runDecoded entryCode t).sp := by rw [a.stack, b.stack, same.sp]
  exact congrArg₂ List.append (same.entry_events hs ht)
    (congrArg List.singleton (call_observation_public 0x2e4#64 pc sp))

private theorem trace_lift {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasLiftTrace s u a) (right : hasLiftTrace t v b)
    (pcU : u.pc = s.pc + 0x40#64) (pcV : v.pc = t.pc + 0x40#64) :
    a = b := by
  obtain ⟨childA, traceA, runA, _⟩ := left
  obtain ⟨childB, traceB, runB, _⟩ := right
  have endA := pcU.trans hs.liftRegisters.lr.symm
  have endB := pcV.trans ht.liftRegisters.lr.symm
  obtain ⟨events, p, q, n, _, _, _, _, _, _, completeA, completeB⟩ :=
    (same.lift hs ht).first_return_trace hs.liftEntry ht.liftEntry hs.liftContinuation ht.liftContinuation
      (idle _) (idle _) 0 0
  have eA := (completeA childA u runA).2 endA
  have eB := (completeB childB v runB).2 endB
  rw [traceA, traceB, eA, eB, same.lift_entry_events hs ht]

private theorem gate_event {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (status : s.readReg64 .x0 = t.readReg64 .x0) :
    instructionObservation rejectGate s = instructionObservation rejectGate t := by
  change (⟨s.pc, (execute rejectGate s).pc, s.sp, (execute rejectGate s).sp, []⟩ : InstructionObservation) =
    ⟨t.pc, (execute rejectGate t).pc, t.sp, (execute rejectGate t).sp, []⟩
  rw [reject_step, reject_step, status]
  split
  all_goals simp [Arm64.State.advancePC, Arm64.State.setPC, pc, sp]

theorem WrapperPublic.dispatch_trace {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasDispatchTrace s u a) (right : hasDispatchTrace t v b)
    (status : u.readReg64 .x0 = v.readReg64 .x0) : a = b := by
  obtain ⟨beforeA, headA, liftA, traceA, _, pcA, spA, statusA⟩ := left
  obtain ⟨beforeB, headB, liftB, traceB, _, pcB, spB, statusB⟩ := right
  have head := trace_lift same hs ht liftA liftB pcA pcB
  have compared : beforeA.readReg64 .x0 = beforeB.readReg64 .x0 := statusA.trans (status.trans statusB.symm)
  have pc : beforeA.pc = beforeB.pc := by rw [pcA, pcB, same.pc]
  have sp : beforeA.sp = beforeB.sp := by rw [spA, spB, same.sp]
  rw [traceA, traceB, head, gate_event pc sp compared]

theorem exit_events {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (gs : ExitAccess s) (gt : ExitAccess t) (link : (runDecoded leave s).pc = (runDecoded leave t).pc) :
    decodedEvents leave s = decodedEvents leave t := by
  have pop := sp_immediate_observation_eq .ADD 832 false s t pc sp
  have loc : (popped s).pc = (popped t).pc := congrArg (fun p => p + 4#64) pc
  have sameSP : (popped s).sp = (popped t).sp := congrArg (fun p => p + 832#64) sp
  have ready (u : State) (h : ExitAccess u) : (popped u).spAligned = true :=
    beq_iff_eq.mpr h.aligned
  have sameLR : (popped s).mem.read64 ((popped s).sp + 8#64) =
      (popped t).mem.read64 ((popped t).sp + 8#64) := by
    change s.mem.read64 (s.sp + 832#64 + 8#64) = t.mem.read64 (t.sp + 832#64 + 8#64)
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact (exit_effect s gs).pc.symm.trans (link.trans (exit_effect t gt).pc)
  have restore : decodedEvents (restoreCode 96#64) (popped s) =
      decodedEvents (restoreCode 96#64) (popped t) := by
    rw [restore_code_events _ _ (ready s gs) gs.readable,
      restore_code_events _ _ (ready t gt) gt.readable, sameLR, loc, sameSP]
  change decodedEvents ([address .sp .sp 832] ++ restoreCode 96#64) s =
    decodedEvents ([address .sp .sp 832] ++ restoreCode 96#64) t
  rw [decodedEvents_append, decodedEvents_append, pop_effect, pop_effect]
  exact congrArg₂ List.append (congrArg List.singleton pop) restore

private theorem WrapperPublic.reject_trace {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasRejectedTrace s u a) (right : hasRejectedTrace t v b)
    (pc : u.pc = v.pc) : a = b := by
  obtain ⟨p, preA, dispatchA, traceA, locA, spA, statusA, exitA, rfl⟩ := left
  obtain ⟨q, preB, dispatchB, traceB, locB, spB, statusB, exitB, rfl⟩ := right
  have head := same.dispatch_trace hs ht dispatchA dispatchB (statusA.trans statusB.symm)
  have loc : p.pc = q.pc := by rw [locA, locB, same.pc]
  have sp : p.sp = q.sp := by rw [spA, spB, same.sp]
  rw [traceA, traceB, head, exit_events loc sp exitA exitB pc]

theorem WrapperPublic.read_r_trace {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasReadRTrace s u a) (right : hasReadRTrace t v b)
    (liveU : u.status = .Running) (liveV : v.status = .Running) : a = b := by
  obtain ⟨as, ta, da, pa, sa, _, za, ra, rfl, rfl⟩ := left
  obtain ⟨bs, tb, db, pb, sb, _, zb, rb, rfl, rfl⟩ := right
  have front := same.dispatch_trace hs ht da db (za.trans zb.symm)
  have pc : as.pc = bs.pc := by rw [pa, pb, same.pc]
  have sp : as.sp = bs.sp := by rw [sa, sb, same.sp]
  have registers : PublicRegisters [21#5] as bs := by
    refine ⟨pc, sp, ?_⟩
    intro reg member
    obtain rfl := List.mem_singleton.mp member
    exact ra.signature.trans (same.signaturePointer.trans rb.signature.symm)
  let flow := fixedRegisters [21#5] loadR
  have tail := (paired_flow flow registers (fun h => by cases h) (by decide +kernel) liveU liveV).1
  change decodedEvents loadR as = decodedEvents loadR bs at tail
  rw [front, tail]

theorem WrapperPublic.scoped {s t : State} (h : WrapperPublic s t) :
    WrapperPublic (view s) (view t) :=
  ⟨h.pc, h.sp, h.source, h.hashPointer, h.signaturePointer, h.destination, h.link,
    h.tag, h.coordinate, h.hash, h.r, h.sValue⟩

theorem scheduleOnView {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : Crypto.ARM64.Linked.LinkedExecution (images s.pc) (view s) events t)
    (env : BorrowEnvironment (scope s) (fun _ => True)) (tick : Nat)
    (first : t.pc = s.readReg64 .lr) :
    ∃ out, Crypto.ARM64.Linked.LinkedSchedule (images s.pc) env tick s events out ∧
      out.pc = s.readReg64 .lr := by
  have cpu : CPUProjection (view s) = CPUProjection s := scoped_state_cpu (scope s) s
  have borrow : ChildBorrow (scope s) (scope s) := ⟨fun _ held => held, fun _ held => held⟩
  obtain ⟨out, executed, preserved, _, _⟩ :=
    Discv5.MessageDecrypt.ARM64.LinkedExecution.schedule_refined run borrow env
      (view_permissions s) tick s cpu h.view_refines
  exact ⟨out, executed, (congrArg State.pc preserved).symm.trans first⟩

theorem WrapperPublic.scheduled_reject_trace {s t : State} (same : WrapperPublic s t)
    (hs : Entry s) (ht : Entry t) (invalid : Secp256k1LiftX.liftX (inputTag s) (inputX s) = none)
    {ea : BorrowEnvironment (scope s) (fun _ => True)} {eb : BorrowEnvironment (scope t) (fun _ => True)}
    {i j : Nat} {u v : State} {a b : List InstructionObservation}
    (left : Crypto.ARM64.Linked.LinkedSchedule (images s.pc) ea i s a u)
    (right : Crypto.ARM64.Linked.LinkedSchedule (images t.pc) eb j t b v)
    (retU : u.pc = s.readReg64 .lr) (retV : v.pc = t.readReg64 .lr) :
    a = b := by
  have invalidT : Secp256k1LiftX.liftX (inputTag t) (inputX t) = none := by
    rw [← same.tag, ← same.coordinate]
    exact invalid
  obtain ⟨ta, sa, ra, pa, _, fa, _⟩ := hs.admitView.reject invalid
  obtain ⟨tb, sb, rb, pb, _, fb, _⟩ := ht.admitView.reject invalidT
  have trace := same.scoped.reject_trace hs.admitView ht.admitView pa pb (fa.trans (same.link.trans fb.symm))
  obtain ⟨na, scheduleA, endA⟩ := scheduleOnView hs ra ea i fa
  obtain ⟨nb, scheduleB, endB⟩ := scheduleOnView ht rb eb j fb
  have la := (first_return_unique left scheduleA retU endA hs.continuationUnfetched).1
  have lb := (first_return_unique right scheduleB retV endB ht.continuationUnfetched).1
  exact la.trans (trace.trans lb.symm)

theorem WrapperPublic.zero_r_trace {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasZeroRTrace s u a) (right : hasZeroRTrace t v b) (next : u.pc = v.pc) : a = b := by
  obtain ⟨as, ta, ra, pa, sa, la, rfl, rfl⟩ := left
  obtain ⟨bs, tb, rb, pb, sb, lb, rfl, rfl⟩ := right
  have front := same.read_r_trace hs ht ra rb la lb
  have loc : as.pc = bs.pc := by rw [pa, pb, same.pc]
  have stack : as.sp = bs.sp := by rw [sa, sb, same.sp]
  have stackAfter (a : State) : (execute zeroR a).sp = a.sp := by
    rw [zero_r_step]
    split <;> rfl
  have gate : instructionObservation zeroR as = instructionObservation zeroR bs := by
    change (⟨as.pc, (execute zeroR as).pc, as.sp, (execute zeroR as).sp, []⟩ : InstructionObservation) =
      ⟨bs.pc, (execute zeroR bs).pc, bs.sp, (execute zeroR bs).sp, []⟩
    rw [loc, stack, next, stackAfter, stackAfter, stack]
  rw [front, gate]

open Arm64 in
private theorem comparison_events (s : State) :
    decodedEvents compareModulus s = compareEvents s.pc s.sp := by
  simp (config := {decide := true}) [compareModulus, compareEvents, decodedEvents, instructionObservation,
    dataAccesses, execInstWithSvc, execAddSubShift, execAddSubCarry, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, State.setPState, State.advancePC, BitVec.add_assoc]

theorem WrapperPublic.compare_r_trace {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasCompareRTrace s u a) (right : hasCompareRTrace t v b)
    (liveU : u.status = .Running) (liveV : v.status = .Running) : a = b := by
  obtain ⟨as, ta, ra, pa, sa, _, oa, rfl, rfl⟩ := left
  obtain ⟨bs, tb, rb, pb, sb, _, ob, rfl, rfl⟩ := right
  have loc : as.pc = bs.pc := by rw [pa, pb, same.pc]
  have stack : as.sp = bs.sp := by rw [sa, sb, same.sp]
  have front := same.zero_r_trace hs ht ra rb loc
  have registers : PublicRegisters [26#5] as bs := by
    refine ⟨loc, stack, ?_⟩
    intro reg member
    obtain rfl := List.mem_singleton.mp member
    rw [show as.readReg64 .x26 = _ from oa, show bs.readReg64 .x26 = _ from ob, same.pc]
  let flow := fixedRegisters [26#5] (loadBound .x26)
  have liveA : (runDecoded (operations flow) as).status = .Running := by
    rw [compareR, run_append, (compare_effect _).status] at liveU
    exact liveU
  have liveB : (runDecoded (operations flow) bs).status = .Running := by
    rw [compareR, run_append, (compare_effect _).status] at liveV
    exact liveV
  obtain ⟨tail, regs⟩ := paired_flow flow registers (fun h => by cases h) (by decide +kernel) liveA liveB
  change decodedEvents (loadBound .x26) as = decodedEvents (loadBound .x26) bs at tail
  have location : (runDecoded (loadBound .x26) as).pc = (runDecoded (loadBound .x26) bs).pc := regs.pc
  have stackEnd : (runDecoded (loadBound .x26) as).sp = (runDecoded (loadBound .x26) bs).sp := regs.stack
  rw [front, compareR, decodedEvents_append, decodedEvents_append, tail,
    comparison_events, comparison_events, location, stackEnd]

theorem WrapperPublic.range_r_trace {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasRangeRTrace s u a) (right : hasRangeRTrace t v b) (next : u.pc = v.pc) : a = b := by
  obtain ⟨as, ta, ra, pa, sa, la, rfl, rfl⟩ := left
  obtain ⟨bs, tb, rb, pb, sb, lb, rfl, rfl⟩ := right
  have front := same.compare_r_trace hs ht ra rb la lb
  have loc : as.pc = bs.pc := by rw [pa, pb, same.pc]
  have stack : as.sp = bs.sp := by rw [sa, sb, same.sp]
  have stackAfter (a : State) : (execute rangeR a).sp = a.sp := by
    rw [range_r_step]
    split <;> rfl
  have gate : instructionObservation rangeR as = instructionObservation rangeR bs := by
    change (⟨as.pc, (execute rangeR as).pc, as.sp, (execute rangeR as).sp, []⟩ : InstructionObservation) =
      ⟨bs.pc, (execute rangeR bs).pc, bs.sp, (execute rangeR bs).sp, []⟩
    rw [loc, stack, next, stackAfter, stackAfter, stack]
  rw [front, gate]

private def readSFlow : PublicFlow :=
  [(address .x15 .sp 544, [15#5, 21#5])] ++
    fixedRegisters [15#5, 21#5] ((storeScalar 544).drop 1) ++
    [(address .x15 .x21 32, [15#5])] ++
    fixedRegisters [15#5] (loadBE .x15 ++ testZero)

theorem WrapperPublic.read_s_trace {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasReadSTrace s u a) (right : hasReadSTrace t v b)
    (liveU : u.status = .Running) (liveV : v.status = .Running) : a = b := by
  obtain ⟨as, ta, da, pa, sa, _, ra, rfl, rfl⟩ := left
  obtain ⟨bs, tb, db, pb, sb, _, rb, rfl, rfl⟩ := right
  have pc : as.pc = bs.pc := by rw [pa, pb, same.pc]
  have front := same.range_r_trace hs ht da db pc
  have sp : as.sp = bs.sp := by rw [sa, sb, same.sp]
  have registers : PublicRegisters [21#5] as bs := by
    refine ⟨pc, sp, ?_⟩
    intro reg member
    obtain rfl := List.mem_singleton.mp member
    exact ra.trans (same.signaturePointer.trans rb.symm)
  have tail := (paired_flow readSFlow registers (fun h => by cases h) (by decide +kernel) liveU liveV).1
  change decodedEvents loadS as = decodedEvents loadS bs at tail
  rw [front, tail]

theorem WrapperPublic.zero_s_trace {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasZeroSTrace s u a) (right : hasZeroSTrace t v b) (next : u.pc = v.pc) : a = b := by
  obtain ⟨as, ta, ra, pa, sa, la, rfl, rfl⟩ := left
  obtain ⟨bs, tb, rb, pb, sb, lb, rfl, rfl⟩ := right
  have front := same.read_s_trace hs ht ra rb la lb
  have loc : as.pc = bs.pc := by rw [pa, pb, same.pc]
  have stack : as.sp = bs.sp := by rw [sa, sb, same.sp]
  have stackAfter (a : State) : (execute zeroS a).sp = a.sp := by
    rw [zero_s_step]
    split <;> rfl
  have gate : instructionObservation zeroS as = instructionObservation zeroS bs := by
    change (⟨as.pc, (execute zeroS as).pc, as.sp, (execute zeroS as).sp, []⟩ : InstructionObservation) =
      ⟨bs.pc, (execute zeroS bs).pc, bs.sp, (execute zeroS bs).sp, []⟩
    rw [loc, stack, next, stackAfter, stackAfter, stack]
  rw [front, gate]

open Arm64 in
private theorem lowComparisonEvents (s : State) :
    decodedEvents compareLowS s = compareEvents s.pc s.sp := by
  simp (config := {decide := true}) [compareLowS, compareEvents, decodedEvents, instructionObservation,
    dataAccesses, execInstWithSvc, execAddSubShift, execAddSubCarry, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, State.setPState, State.advancePC, BitVec.add_assoc]

private def lowBoundFlow : PublicFlow :=
  [(.adr false .x17 0x1334, [17#5])] ++ fixedRegisters [17#5] (loadBound .x17)

theorem WrapperPublic.compare_s_trace {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasCompareSTrace s u a) (right : hasCompareSTrace t v b)
    (liveU : u.status = .Running) (liveV : v.status = .Running) : a = b := by
  obtain ⟨as, ta, ra, pa, sa, _, rfl, rfl⟩ := left
  obtain ⟨bs, tb, rb, pb, sb, _, rfl, rfl⟩ := right
  have pc : as.pc = bs.pc := by rw [pa, pb, same.pc]
  have sp : as.sp = bs.sp := by rw [sa, sb, same.sp]
  have front := same.zero_s_trace hs ht ra rb pc
  have registers : PublicRegisters [] as bs := ⟨pc, sp, fun _ h => (List.not_mem_nil h).elim⟩
  have splitCode : compareS = operations lowBoundFlow ++ compareLowS := rfl
  have liveA : (runDecoded (operations lowBoundFlow) as).status = .Running := by
    rw [splitCode, run_append, (compare_low_s_effect _).live] at liveU
    exact liveU
  have liveB : (runDecoded (operations lowBoundFlow) bs).status = .Running := by
    rw [splitCode, run_append, (compare_low_s_effect _).live] at liveV
    exact liveV
  obtain ⟨tail, regs⟩ := paired_flow lowBoundFlow registers (fun h => by cases h) (by decide +kernel) liveA liveB
  rw [front, splitCode, decodedEvents_append, decodedEvents_append, tail,
    lowComparisonEvents, lowComparisonEvents, regs.pc, regs.stack]

theorem WrapperPublic.range_s_trace {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasRangeSTrace s u a) (right : hasRangeSTrace t v b) (next : u.pc = v.pc) : a = b := by
  obtain ⟨as, ta, ra, pa, sa, la, rfl, rfl⟩ := left
  obtain ⟨bs, tb, rb, pb, sb, lb, rfl, rfl⟩ := right
  have front := same.compare_s_trace hs ht ra rb la lb
  have loc : as.pc = bs.pc := by rw [pa, pb, same.pc]
  have stack : as.sp = bs.sp := by rw [sa, sb, same.sp]
  have stackAfter (a : State) : (execute rangeS a).sp = a.sp := by
    rw [range_s_step]
    split <;> rfl
  have gate : instructionObservation rangeS as = instructionObservation rangeS bs := by
    change (⟨as.pc, (execute rangeS as).pc, as.sp, (execute rangeS as).sp, []⟩ : InstructionObservation) =
      ⟨bs.pc, (execute rangeS bs).pc, bs.sp, (execute rangeS bs).sp, []⟩
    rw [loc, stack, next, stackAfter, stackAfter, stack]
  rw [front, gate]

private def saveSFlow : PublicFlow :=
  [(address .x15 .sp 576, [15#5])] ++ fixedRegisters [15#5] ((storeScalar 576).drop 1)

theorem WrapperPublic.accept_signature_trace {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasAcceptedSignatureTrace s u a) (right : hasAcceptedSignatureTrace t v b)
    (liveU : u.status = .Running) (liveV : v.status = .Running) : a = b := by
  obtain ⟨as, ta, da, pa, sa, _, rfl, rfl⟩ := left
  obtain ⟨bs, tb, db, pb, sb, _, rfl, rfl⟩ := right
  have pc : as.pc = bs.pc := by rw [pa, pb, same.pc]
  have sp : as.sp = bs.sp := by rw [sa, sb, same.sp]
  have front := same.range_s_trace hs ht da db pc
  have registers : PublicRegisters [] as bs := ⟨pc, sp, fun _ h => (List.not_mem_nil h).elim⟩
  have tail := (paired_flow saveSFlow registers (fun h => by cases h) (by decide +kernel) liveU liveV).1
  change decodedEvents (storeScalar 576) as = decodedEvents (storeScalar 576) bs at tail
  rw [front, tail]

end Discv5.Imported.Secp256k1Verify.ARM64
