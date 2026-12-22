import Proofs.Discv5DeriveKeysARM64Confidential

/- Retain the supplier's step bounds while constructing a shared trace.
   The caller resumes on executable code, so termination at a fetch fault
   cannot be used to identify two independent HKDF executions. -/
namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Baseline Crypto.Reference
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution routineAddress rangeEvents range_agree_on
  KeyWholeTrace key_whole_trace_equal)

set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

open Crypto.HMACSHA256.ARM64 (keyStepBound finishStepBound)

theorem ExpandInvocation.bounded_seed {base : Addr} {a b : ExpandInvocation base}
    (same : a.Public b) (success : expandStatus a.buffers a.prk a.info a.length = 0) :
    ∃ headA headB events,
      LinkedExecution base a.state events headA ∧ LinkedExecution base b.state events headB ∧
      LoopInvariant base a.buffers a.state headA a.prk a.info a.length 0 ∧
      LoopInvariant base b.buffers b.state headB b.prk b.info b.length 0 ∧
      events.length ≤ 50 + keyStepBound a.prk.bytes.size +
        6 * (a.info.bytes.size / 8) + 5 * (a.info.bytes.size % 8) := by
  have ok := ExpandInvocation.status_public same |>.symm.trans success
  obtain ⟨pub, stack, link⟩ := same
  have stack' : localStack a.state = localStack b.state := congrArg (· - 192#64) stack
  have roomA := expand_room_of_success success
  have roomB := expand_room_of_success ok
  obtain ⟨checkedA, observedA, startA, startACount, preA, shapeA⟩ := a.caller.preflight
  obtain ⟨checkedB, observedB, startB, _, preB, shapeB⟩ := b.caller.preflight
  have starts : observedA = observedB := shapeA.trans ((ExpandInvocation.preflight_public ⟨pub, stack, link⟩).trans shapeB.symm)
  have atA := preA.destination
  have atB := preB.destination
  rw [success] at atA
  rw [ok] at atB
  have readyAt : checkedA.pc = checkedB.pc := atA.1.trans atB.1.symm
  have readyStack : checkedA.sp = checkedB.sp := preA.sp.trans (stack'.trans preB.sp.symm)
  obtain ⟨keyA, keyEventsA, keyRunA, keyRunACount, keyedA, helperA, callShapeA, keyTraceA⟩ :=
    a.caller.normalize_key startA preA success
  obtain ⟨keyB, keyEventsB, keyRunB, _, keyedB, helperB, callShapeB, keyTraceB⟩ :=
    b.caller.normalize_key startB preB ok
  have keyArgs := (range_agree_on (before := []) (after := []) (by decide +kernel)
    (expand_key_arguments base checkedA atA.1) (expand_key_arguments base checkedB atB.1)
    preA.live preB.live readyAt readyStack (by simp [RegistersAgree])).1
  have keyBody := key_whole_trace_equal keyTraceA keyTraceB
    ⟨rfl, readyStack, preA.params.prk.trans (pub.prkAddress.trans preB.params.prk.symm),
      congrArg (· + 96#64) readyStack, rfl, pub.prkOffset, pub.prkCount⟩
  have keys : keyEventsA = keyEventsB := by rw [callShapeA, callShapeB, keyArgs, keyBody]
  obtain ⟨copyA, copiesA, copyRunA, copyRunACount, copiedA, copyShapeA, infoSetupA⟩ :=
    a.caller.copy_info roomA (startA.append keyRunA) keyedA
  obtain ⟨copyB, copiesB, copyRunB, _, copiedB, copyShapeB, infoSetupB⟩ :=
    b.caller.copy_info roomB (startB.append keyRunB) keyedB
  have infoAt : keyA.readReg64 .x20 = keyB.readReg64 .x20 :=
    keyedA.params.info.trans (pub.infoAddress.trans keyedB.params.info.symm)
  have infoSetup := (range_agree_on (before := [.x20]) (after := []) (by decide +kernel)
    infoSetupA infoSetupB keyedA.live keyedB.live (keyedA.pc.trans keyedB.pc.symm)
    (keyedA.sp.trans (stack'.trans keyedB.sp.symm))
    (by intro r found; obtain rfl := List.mem_singleton.mp found; exact infoAt)).1
  have copies : copiesA = copiesB := by
    rw [copyShapeA, copyShapeB, infoSetup, stack', pub.infoAddress, pub.scratchAddress, pub.infoOffset, pub.infoCount]
  let throughA := (startA.append keyRunA).append copyRunA
  let throughB := (startB.append keyRunB).append copyRunB
  obtain ⟨headA, seedA, seedRunA, seedRunACount, invA, seedShapeA, writeA⟩ := a.caller.seed_loop roomA throughA copiedA
  obtain ⟨headB, seedB, seedRunB, _, invB, seedShapeB, writeB⟩ := b.caller.seed_loop roomB throughB copiedB
  have scratch : copyA.readReg64 .x21 = copyB.readReg64 .x21 :=
    copiedA.params.scratch.trans (pub.scratchAddress.trans copiedB.params.scratch.symm)
  have output : copyA.readReg64 .x22 = copyB.readReg64 .x22 :=
    copiedA.params.output.trans (pub.outputAddress.trans copiedB.params.output.symm)
  have readyPC : copyA.pc = copyB.pc := copiedA.pc.trans copiedB.pc.symm
  have readySP : copyA.sp = copyB.sp := copiedA.sp.trans (stack'.trans copiedB.sp.symm)
  have writeHeader := (range_agree_on (before := [.x21, .x22]) (after := []) (by decide +kernel)
    writeA writeB copiedA.live copiedB.live readyPC readySP (by
      intro r found
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl
      · exact scratch
      · exact output)).1
  have registers := (range_agree_on (before := []) (after := []) (by decide +kernel)
    (expand_seed_registers (seedHeader copyA)) (expand_seed_registers (seedHeader copyB))
    copiedA.live copiedB.live (congrArg (· + 24#64) readyPC) readySP (by simp [RegistersAgree])).1
  have seeds : seedA = seedB := by rw [seedShapeA, seedShapeB, writeHeader, registers]
  have both : ((observedA ++ keyEventsA) ++ copiesA) ++ seedA =
      ((observedB ++ keyEventsB) ++ copiesB) ++ seedB := by rw [starts, keys, copies, seeds]
  refine ⟨headA, headB, _, throughA.append seedRunA, both.symm ▸ throughB.append seedRunB, invA, invB, ?_⟩
  simp only [List.length_append]
  omega

end Crypto.HKDFSHA256.ARM64

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution NativeEnvironment CostedScheduledExecution routineAddress
  rangeEvents range_agree_on runRange decodeRange instructionUnits)

set_option maxRecDepth 8192
set_option maxHeartbeats 6800000

open Crypto.HMACSHA256.ARM64 (finishStepBound shaStepBound)

private theorem finish_mono {length cap : Nat} (h : length ≤ cap) :
    finishStepBound length ≤ finishStepBound cap := by
  unfold finishStepBound shaStepBound
  omega

private theorem same_exit_trace {a b : Arm64.State}
    (pc : a.pc = b.pc) (sp : a.sp = b.sp)
    (atA : (loopGuard a).pc = (loopGuard b).pc)
    (liveA : a.status = .Running) (liveB : b.status = .Running) :
    rangeEvents expand 0xe8 2 a ++ rangeEvents expand 0x1e0 1 (loopGuard a) =
      rangeEvents expand 0xe8 2 b ++ rangeEvents expand 0x1e0 1 (loopGuard b) := by
  have branch := expand_loop_guard_trace pc sp atA liveA liveB
  have zero (s : Arm64.State) :
      runRange expand 0x1e0 1 s = some ((s.writeReg64 .x0 0#64).setPC (s.pc + 4#64)) := by
    have h : decodeRange expand 0x1e0 1 = some [.moveWide .W64 .MOVZ .x0 0#16 0] := by decide +kernel
    rw [runRange, h]
    rfl
  have status := (range_agree_on (before := []) (after := []) (by decide +kernel)
    (zero (loopGuard a)) (zero (loopGuard b)) liveA liveB atA sp (by simp [RegistersAgree])).1
  rw [branch, status]

theorem ExpandInvocation.bounded_results {base : Addr} {a b : ExpandInvocation base}
    (same : a.Public b) :
    ∃ outA outB events, LinkedExecution base a.state events outA ∧ LinkedExecution base b.state events outB ∧
      ExpandResult a.buffers a.state outA a.prk a.info a.length (fun _ => True) ∧
      ExpandResult b.buffers b.state outB b.prk b.info b.length (fun _ => True) ∧
      events.length ≤ expandStepBound a.prk.bytes.size a.info.bytes.size := by
  let limit := hkdfBlockCount a.length
  let limitB := hkdfBlockCount b.length
  have publicArgs := same.1
  have stack : localStack a.state = localStack b.state := congrArg (· - 192#64) same.2.1
  have link := same.2.2
  have sameStatus := ExpandInvocation.status_public same
  by_cases success : expandStatus a.buffers a.prk a.info a.length = 0
  · have successB := sameStatus.symm.trans success
    have roomA := expand_room_of_success success
    have roomB := expand_room_of_success successB
    have loops : limit = limitB := congrArg hkdfBlockCount publicArgs.length
    obtain ⟨firstA, firstB, firstObs, frontA, frontB, invA, invB, seedBound⟩ :=
      ExpandInvocation.bounded_seed same success
    let cost := 116 + finishStepBound (97 + a.info.bytes.size)
    have run_loop (fuel index : Nat) (complete : index + fuel = limit)
        (headA headB : Arm64.State) (events : List InstructionObservation)
        (left : LinkedExecution base a.state events headA)
        (right : LinkedExecution base b.state events headB)
        (invA : LoopInvariant base a.buffers a.state headA a.prk a.info a.length index)
        (invB : LoopInvariant base b.buffers b.state headB b.prk b.info b.length index) :
        ∃ endA endB all, LinkedExecution base a.state all endA ∧ LinkedExecution base b.state all endB ∧
          LoopInvariant base a.buffers a.state endA a.prk a.info a.length limit ∧
          LoopInvariant base b.buffers b.state endB b.prk b.info b.length limitB ∧
          all.length ≤ events.length + fuel * cost := by
      induction fuel generalizing index headA headB events with
      | zero =>
        have sameIdx : index = limit := by omega
        exact ⟨headA, headB, events, left, right, sameIdx ▸ invA, (sameIdx.trans loops) ▸ invB, by simp⟩
      | succ fuel ih =>
        have moreA : index < limit := by omega
        have moreB : index < limitB := loops ▸ moreA
        obtain ⟨nextA, stepA, blockA, stepBound, nextInvA, ⟨traceA⟩⟩ := a.caller.expand_block roomA left invA moreA
        obtain ⟨nextB, stepB, blockB, _, nextInvB, ⟨traceB⟩⟩ := b.caller.expand_block roomB right invB moreB
        have trace := traceA.same_trace traceB publicArgs stack
        obtain ⟨x,y,z,r,q,h,k,count⟩ := ih (index + 1) (by omega) nextA nextB (events ++ stepA)
          (left.append blockA) (right.append (trace.symm ▸ blockB)) nextInvA nextInvB
        refine ⟨x,y,z,r,q,h,k,?_⟩
        rw [List.length_append] at count
        rw [Nat.succ_mul]
        have bytes : (hkdfBlockInner a.prk a.info index a.buffers.scratch.bytes).bytes.size ≤
            97 + a.info.bytes.size := by
          rw [hkdfBlockInner_size]
          split <;> omega
        have stepCost : stepA.length ≤ cost := stepBound.trans (Nat.add_le_add_left (finish_mono bytes) _)
        omega
    obtain ⟨endA, endB, events, bodyA, bodyB, finalA, finalB, bodyBound⟩ :=
      run_loop limit 0 (Nat.zero_add _) firstA firstB firstObs frontA frontB invA invB
    obtain ⟨outA, postA, tailA, tailBound, resultA, afterA⟩ := leave_loop a.caller roomA bodyA finalA success
    obtain ⟨outB, postB, tailB, _, resultB, afterB⟩ := leave_loop b.caller roomB bodyB finalB successB
    have atA : (loopGuard endA).pc = routineAddress base expand + 0x1e0#64 := by
      simpa only [limit, lt_irrefl, if_false] using finalA.guard_path roomA (Nat.le_refl _)
    have atB : (loopGuard endB).pc = routineAddress base expand + 0x1e0#64 := by
      simpa only [limitB, lt_irrefl, if_false] using finalB.guard_path roomB (Nat.le_refl _)
    have after := same_exit_trace (finalA.pc.trans finalB.pc.symm)
      (finalA.sp.trans (stack.trans finalB.sp.symm)) (atA.trans atB.symm) finalA.live finalB.live
    have tails : postA = postB := by rw [afterA, afterB, after, stack, link]
    refine ⟨outA, outB, events ++ postA, bodyA.append tailA, bodyB.append (tails.symm ▸ tailB), resultA, resultB, ?_⟩
    have loopBound := Nat.mul_le_mul_right cost (show limit ≤ 255 from hkdfBlockCount_bound a.length roomA.lengthBound)
    simp only [List.length_append,expandStepBound]
    dsimp only [cost] at bodyBound loopBound
    omega
  · have failB : expandStatus b.buffers b.prk b.info b.length ≠ 0 := fun h => success (sameStatus.trans h)
    obtain ⟨outA, xs, runA, count, resultA, obsA⟩ := a.caller.failure_execution success
    obtain ⟨outB, ys, runB, _, resultB, obsB⟩ := b.caller.failure_execution failB
    have trace : xs = ys := by rw [obsA, obsB, ExpandInvocation.preflight_public same, stack, link]
    refine ⟨outA, outB, xs, runA, trace.symm ▸ runB, resultA, resultB, ?_⟩
    unfold expandStepBound
    omega

end Crypto.HKDFSHA256.ARM64
