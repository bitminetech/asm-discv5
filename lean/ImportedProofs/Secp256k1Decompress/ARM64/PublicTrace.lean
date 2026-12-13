import ImportedProofs.Secp256k1Decompress.ARM64.Public
import ImportedProofs.Secp256k1Decompress.ARM64.Scheduled


namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (Instr Program State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Baseline (BorrowScope)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.P256.ModPow.ARM64 (PublicFlow operations fixedRegisters paired_flow address)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode restore_code_events)
open Discv5.MessageDecrypt.ARM64 (idle ChildBorrow)
open Secp256k1LiftX (liftX)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

private theorem trace_lift {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasLiftTrace s u a) (right : hasLiftTrace t v b)
    (pcU : u.pc = s.pc + 0x34#64) (pcV : v.pc = t.pc + 0x34#64) :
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

private theorem trace_dispatch {s t u v : State} {a b : List InstructionObservation}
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

private def affineFlow : PublicFlow := fixedRegisters [] prepareAffine

private theorem prefix_events {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (ls : s.status = .Running) (lt : t.status = .Running) :
    affinePrefixEvents s = affinePrefixEvents t := by
  have low : (runDecoded (operations affineFlow) s).status = .Running := ls
  have high : (runDecoded (operations affineFlow) t).status = .Running := lt
  have start : PublicRegisters [] s t := ⟨pc, sp, fun _ h => (List.not_mem_nil h).elim⟩
  obtain ⟨pre, reg⟩ := paired_flow affineFlow start (fun h => by cases h) (by decide +kernel) low high
  change decodedEvents prepareAffine s = decodedEvents prepareAffine t at pre
  exact congrArg₂ List.append pre (congrArg List.singleton
    (call_observation_public 0x13f0#64 reg.pc reg.stack))

private theorem absent {p : Program} {pc : Word}
    (past : p.code.length ≤ (pc - p.base).toNat) : p.fetch pc = none := by
  unfold Program.fetch Program.readWordOff
  rw [List.drop_eq_nil_of_le past]
  split <;> try rfl
  split <;> rfl

private theorem affine_continuation (t : State) (r : Secp256k1PointAffine.ARM64.Image) :
    (Secp256k1PointAffine.ARM64.images (affineState t).pc r).fetch ((affineState t).readReg64 .lr) = none := by
  have prep := prepare_affine t
  let u := affineState t
  apply absent
  have sub (a b c d : Word) : a + b - (a + c + d) = b - (c + d) := by bv_omega
  cases r with
  | affine =>
    change (Secp256k1PointAffine.ARM64.affineImage 0).code.length ≤ (u.readReg64 .lr - u.pc).toNat
    rw [show u.readReg64 .lr = _ from prep.lr, show u.pc = _ from prep.pc]
    have delta : (t.pc + 12#64) - (t.pc + 0x13f8#64) = 12#64 - 0x13f8#64 := by bv_omega
    rw [delta]
    decide +kernel
  | exponentiate =>
    change 216 ≤ (u.readReg64 .lr - (u.pc + 0xc0#64)).toNat
    rw [show u.readReg64 .lr = _ from prep.lr, show u.pc = _ from prep.pc, sub]
    decide +kernel
  | multiply =>
    change 872 ≤ (u.readReg64 .lr - Crypto.P256.ModPow.ARM64.multiplyBase
      (Secp256k1PointAffine.ARM64.powBase u.pc)).toNat
    rw [Secp256k1PointAffine.ARM64.multiply_base]
    change 872 ≤ (u.readReg64 .lr - (u.pc + 0x1a0#64)).toNat
    rw [show u.readReg64 .lr = _ from prep.lr, show u.pc = _ from prep.pc, sub]
    decide +kernel

private theorem fetched_unique {p q : Program} {s : State} {a b : Instr}
    (left : p.fetchMem s.mem s.pc = some a) (right : q.fetchMem s.mem s.pc = some b) : a = b := by
  unfold Program.fetchMem at left right
  split at left
  · contradiction
  split at left
  · contradiction
  split at left
  · contradiction
  split at right
  · contradiction
  exact Option.some.inj (left.symm.trans right)

private theorem scheduled_trace_unique {R : Type} {images : R → Program} {target : Word}
    {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {s u v : State} {i : Nat} {a b : List InstructionObservation}
    (one : LinkedSchedule images env i s a u) (two : LinkedSchedule images env i s b v)
    (endU : u.pc = target) (endV : v.pc = target) (outside : ∀ r, (images r).fetch target = none) :
    a = b := by
  induction one generalizing v b with
  | nil tick start =>
    cases two with
    | nil => rfl
    | @step _ _ _ _ r _ _ _ fetched _ _ _ _ =>
      have samePC : (env.advance tick start).pc = start.pc :=
        by simpa only [projection_pc] using congrArg State.pc (env.cpu tick start)
      rw [samePC, endU, outside r] at fetched
      contradiction
  | @step tick before out op r tail _ _ fetched actual _ _ _ ih =>
    cases two with
    | nil =>
      have samePC : (env.advance tick before).pc = before.pc :=
        by simpa only [projection_pc] using congrArg State.pc (env.cpu tick before)
      rw [samePC, endV, outside r] at fetched
      contradiction
    | @step _ _ _ next _ _ _ _ _ other _ _ remainder =>
      have equal := fetched_unique actual other
      subst next
      exact congrArg (List.cons _) (ih remainder endU endV)

private theorem borrow_self (b : BorrowScope) : ChildBorrow b b :=
  ⟨fun _ h => h, fun _ h => h⟩

private theorem trace_affine {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasAffineTrace s u a) (right : hasAffineTrace t v b)
    (afterA : u.pc = s.pc + 0x44#64) (afterB : v.pc = t.pc + 0x44#64) : a = b := by
  obtain ⟨beforeA, preA, childA, dispatchA, traceA, pcA, spA, liveA, statusA, admittedA, runA⟩ := left
  obtain ⟨beforeB, preB, childB, dispatchB, traceB, pcB, spB, liveB, statusB, admittedB, runB⟩ := right
  have tracePre := trace_dispatch same hs ht dispatchA dispatchB (statusA.trans statusB.symm)
  have pc : beforeA.pc = beforeB.pc := by rw [pcA, pcB, same.pc]
  have sp : beforeA.sp = beforeB.sp := by rw [spA, spB, same.sp]
  have tracePrefix := prefix_events pc sp liveA liveB
  let p := affineState beforeA
  let q := affineState beforeB
  have pa := prepare_affine beforeA
  have pb := prepare_affine beforeB
  have paired : Secp256k1PointAffine.ARM64.WrapperPublic p q := by
    constructor
    · rw [show p.pc = _ from pa.pc, show q.pc = _ from pb.pc, pc]
    · rw [show p.sp = _ from pa.stack, show q.sp = _ from pb.stack, sp]
    · rw [show p.readReg64 .x0 = _ from pa.output, show q.readReg64 .x0 = _ from pb.output, sp]
    · rw [show p.readReg64 .x1 = _ from pa.input, show q.readReg64 .x1 = _ from pb.input, sp]
    · rw [show p.readReg64 .lr = _ from pa.lr, show q.readReg64 .lr = _ from pb.lr, pc]
  have endA : u.pc = p.readReg64 .lr := by
    rw [afterA, show p.readReg64 .lr = _ from pa.lr, pcA, BitVec.add_assoc]
    rfl
  have endB : v.pc = q.readReg64 .lr := by
    rw [afterB, show q.readReg64 .lr = _ from pb.lr, pcB, BitVec.add_assoc]
    rfl
  obtain ⟨_, _, _, runLeft, runRight⟩ := paired.scheduled_trace admittedA admittedB (borrow_self _) (borrow_self _)
      (idle _) (idle _) 0 0
  have tailA := scheduled_trace_unique runA runLeft.1 endA runLeft.2.2.1.pc (affine_continuation beforeA)
  have tailB := scheduled_trace_unique runB runRight.1 endB runRight.2.2.1.pc (affine_continuation beforeB)
  rw [traceA, traceB, tracePre, tracePrefix, tailA, tailB]

private theorem exit_events {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (gs : ExitAccess s) (gt : ExitAccess t) (link : (runDecoded leave s).pc = (runDecoded leave t).pc) :
    decodedEvents leave s = decodedEvents leave t := by
  have pop := sp_immediate_observation_eq .ADD 160 false s t pc sp
  have loc : (popped s).pc = (popped t).pc := congrArg (fun p => p + 4#64) pc
  have sameSP : (popped s).sp = (popped t).sp := congrArg (fun p => p + 160#64) sp
  have ready (u : State) (h : ExitAccess u) : (popped u).spAligned = true :=
    beq_iff_eq.mpr h.aligned
  have sameLR : (popped s).mem.read64 ((popped s).sp + 8#64) =
      (popped t).mem.read64 ((popped t).sp + 8#64) := by
    change s.mem.read64 (s.sp + 160#64 + 8#64) = t.mem.read64 (t.sp + 160#64 + 8#64)
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact (exit_effect s gs).pc.symm.trans (link.trans (exit_effect t gt).pc)
  have restore : decodedEvents (restoreCode 96#64) (popped s) =
      decodedEvents (restoreCode 96#64) (popped t) := by
    rw [restore_code_events _ _ (ready s gs) gs.readable,
      restore_code_events _ _ (ready t gt) gt.readable, sameLR, loc, sameSP]
  change decodedEvents ([address .sp .sp 160] ++ restoreCode 96#64) s =
    decodedEvents ([address .sp .sp 160] ++ restoreCode 96#64) t
  rw [decodedEvents_append, decodedEvents_append, pop_effect, pop_effect]
  exact congrArg₂ List.append (congrArg List.singleton pop) restore

private theorem trace_reject {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasRejectedTrace s u a) (right : hasRejectedTrace t v b)
    (pc : u.pc = v.pc) : a = b := by
  obtain ⟨p, preA, dispatchA, traceA, locA, spA, statusA, exitA, rfl⟩ := left
  obtain ⟨q, preB, dispatchB, traceB, locB, spB, statusB, exitB, rfl⟩ := right
  have head := trace_dispatch same hs ht dispatchA dispatchB (statusA.trans statusB.symm)
  have loc : p.pc = q.pc := by rw [locA, locB, same.pc]
  have sp : p.sp = q.sp := by rw [spA, spB, same.sp]
  rw [traceA, traceB, head, exit_events loc sp exitA exitB pc]

private theorem trace_accept {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasAcceptedTrace s u a) (right : hasAcceptedTrace t v b)
    (pc : u.pc = v.pc) : a = b := by
  obtain ⟨p, preA, affineA, traceA, liveA, locA, spA, dstA, publishA, exitA, rfl⟩ := left
  obtain ⟨q, preB, affineB, traceB, liveB, locB, spB, dstB, publishB, exitB, rfl⟩ := right
  have head := trace_affine same hs ht affineA affineB locA locB
  have loc : p.pc = q.pc := by rw [locA, locB, same.pc]
  have sp : p.sp = q.sp := by rw [spA, spB, same.sp]
  have dst := dstA.trans (same.destination.trans dstB.symm)
  have registers : PublicRegisters [20#5] p q := by
    refine ⟨loc, sp, ?_⟩
    intro r hit
    obtain rfl := List.mem_singleton.mp hit
    exact dst
  have published := publication_events registers publishA publishB liveA liveB
  have leftDone := publication p publishA
  have rightDone := publication q publishB
  have donePC := leftDone.pc.trans ((congrArg (· + 80#64) loc).trans rightDone.pc.symm)
  have doneSP := leftDone.stack.trans (sp.trans rightDone.stack.symm)
  rw [traceA, traceB, head, published, exit_events donePC doneSP exitA exitB pc]

theorem WrapperPublic.serial_trace {s t u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (left : hasSerialTrace s u a) (right : hasSerialTrace t v b)
    (endA : u.pc = s.readReg64 .lr) (endB : v.pc = t.readReg64 .lr) : a = b := by
  have done := endA.trans (same.link.trans endB.symm)
  unfold hasSerialTrace at left right
  rw [← same.tag, ← same.coordinate] at right
  cases result : liftX (inputTag s) (inputX s) with
  | none =>
    simp only [result] at left right
    exact trace_reject same hs ht left right done
  | some point =>
    simp only [result] at left right
    exact trace_accept same hs ht left right done

theorem WrapperPublic.scheduled_trace {s t : State} (same : WrapperPublic s t)
    (hs : Entry s) (ht : Entry t)
    (is : (readLimbs s.mem (s.pc + 0x1b48#64)).value = Secp256k1PointAffine.inverseExponent)
    (it : (readLimbs t.mem (t.pc + 0x1b48#64)).value = Secp256k1PointAffine.inverseExponent)
    (os : ∀ r, (images s.pc r).fetch (s.readReg64 .lr) = none)
    (ot : ∀ r, (images t.pc r).fetch (t.readReg64 .lr) = none)
    (es : BorrowEnvironment (scope s) (fun _ => True))
    (et : BorrowEnvironment (scope t) (fun _ => True)) (i j : Nat) :
    ∃ events u v, LinkedSchedule (images s.pc) es i s events u ∧
      LinkedSchedule (images t.pc) et j t events v ∧ ScheduledResult s u ∧ ScheduledResult t v := by
  obtain ⟨a, beforeU, runU, _, resultU, traceU, _⟩ := hs.admit_view.serial_first_return is os
  obtain ⟨b, beforeV, runV, _, resultV, traceV, _⟩ := ht.admit_view.serial_first_return it ot
  have sameView : WrapperPublic (view s) (view t) :=
    ⟨same.pc, same.sp, same.source, same.destination, same.link, same.tag, same.coordinate⟩
  have sameTrace := sameView.serial_trace hs.admit_view ht.admit_view traceU traceV
    resultU.continuation resultV.continuation
  obtain ⟨u, scheduleU, afterU⟩ := hs.schedule_serial runU resultU traceU es i
  obtain ⟨v, scheduleV, afterV⟩ := ht.schedule_serial runV resultV traceV et j
  exact ⟨a, u, v, scheduleU, sameTrace.symm ▸ scheduleV, afterU, afterV⟩

end Discv5.Imported.Secp256k1Decompress.ARM64
