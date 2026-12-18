import Proofs.Discv5DeriveKeysARM64ExtractPublic


namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution NativeEnvironment CostedScheduledExecution routineAddress
  rangeEvents range_agree_on runRange decodeRange instructionUnits)

set_option maxRecDepth 8192
set_option maxHeartbeats 6800000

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

theorem ExpandInvocation.matched_results {base : Addr} {a b : ExpandInvocation base}
    (same : a.Public b) :
    ∃ outA outB events, LinkedExecution base a.state events outA ∧ LinkedExecution base b.state events outB ∧
      ExpandResult a.buffers a.state outA a.prk a.info a.length (fun _ => True) ∧
      ExpandResult b.buffers b.state outB b.prk b.info b.length (fun _ => True) := by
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
    obtain ⟨firstA, firstB, firstObs, frontA, frontB, invA, invB⟩ :=
      ExpandInvocation.success_seed_agree same success
    have run_loop (fuel index : Nat) (complete : index + fuel = limit)
        (headA headB : Arm64.State) (events : List InstructionObservation)
        (left : LinkedExecution base a.state events headA)
        (right : LinkedExecution base b.state events headB)
        (invA : LoopInvariant base a.buffers a.state headA a.prk a.info a.length index)
        (invB : LoopInvariant base b.buffers b.state headB b.prk b.info b.length index) :
        ∃ endA endB all, LinkedExecution base a.state all endA ∧ LinkedExecution base b.state all endB ∧
          LoopInvariant base a.buffers a.state endA a.prk a.info a.length limit ∧
          LoopInvariant base b.buffers b.state endB b.prk b.info b.length limitB := by
      induction fuel generalizing index headA headB events with
      | zero =>
        have sameIdx : index = limit := by omega
        exact ⟨headA, headB, events, left, right, sameIdx ▸ invA, (sameIdx.trans loops) ▸ invB⟩
      | succ fuel ih =>
        have moreA : index < limit := by omega
        have moreB : index < limitB := loops ▸ moreA
        obtain ⟨nextA, stepA, blockA, _, nextInvA, ⟨traceA⟩⟩ := a.caller.expand_block roomA left invA moreA
        obtain ⟨nextB, stepB, blockB, _, nextInvB, ⟨traceB⟩⟩ := b.caller.expand_block roomB right invB moreB
        have trace := traceA.same_trace traceB publicArgs stack
        exact ih (index + 1) (by omega) nextA nextB (events ++ stepA)
          (left.append blockA) (right.append (trace.symm ▸ blockB)) nextInvA nextInvB
    obtain ⟨endA, endB, events, bodyA, bodyB, finalA, finalB⟩ :=
      run_loop limit 0 (Nat.zero_add _) firstA firstB firstObs frontA frontB invA invB
    obtain ⟨outA, postA, tailA, _, resultA, afterA⟩ := leave_loop a.caller roomA bodyA finalA success
    obtain ⟨outB, postB, tailB, _, resultB, afterB⟩ := leave_loop b.caller roomB bodyB finalB successB
    have atA : (loopGuard endA).pc = routineAddress base expand + 0x1e0#64 := by
      simpa only [limit, lt_irrefl, if_false] using finalA.guard_path roomA (Nat.le_refl _)
    have atB : (loopGuard endB).pc = routineAddress base expand + 0x1e0#64 := by
      simpa only [limitB, lt_irrefl, if_false] using finalB.guard_path roomB (Nat.le_refl _)
    have after := same_exit_trace (finalA.pc.trans finalB.pc.symm)
      (finalA.sp.trans (stack.trans finalB.sp.symm)) (atA.trans atB.symm) finalA.live finalB.live
    have tails : postA = postB := by rw [afterA, afterB, after, stack, link]
    exact ⟨outA, outB, events ++ postA, bodyA.append tailA, bodyB.append (tails.symm ▸ tailB), resultA, resultB⟩
  · have failB : expandStatus b.buffers b.prk b.info b.length ≠ 0 := fun h => success (sameStatus.trans h)
    obtain ⟨outA, xs, runA, _, resultA, obsA⟩ := a.caller.failure_execution success
    obtain ⟨outB, ys, runB, _, resultB, obsB⟩ := b.caller.failure_execution failB
    have trace : xs = ys := by rw [obsA, obsB, ExpandInvocation.preflight_public same, stack, link]
    exact ⟨outA, outB, xs, runA, trace.symm ▸ runB, resultA, resultB⟩

end Crypto.HKDFSHA256.ARM64

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell program codeLoaded_iff)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

open Crypto.HKDFSHA256.ARM64
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256 (ExpandPublic)

structure PairedRun (c : ExpandInvocation base) (v : State)
    (events : List Crypto.ARM64.Imported.InstructionObservation) : Prop where
  run : NativeExecution base c.state events v
  result : ExpandResult c.buffers c.state v c.prk c.info c.length (fun _ => True)

theorem paired {other : Address} {c : ExpandInvocation base} {d : ExpandInvocation other}
    (eq : base = other)
    (same : ExpandPublic c.buffers d.buffers c.prk c.info d.prk d.info c.length d.length)
    (sp : c.state.sp = d.state.sp)
    (link : c.state.readReg64 .lr = d.state.readReg64 .lr) :
    ∃ x y events, PairedRun c x events ∧ PairedRun d y events := by
  subst other
  have pub : c.Public d := ⟨same, sp, link⟩
  obtain ⟨x, y, trace, first, second, ok, good⟩ := ExpandInvocation.matched_results pub
  exact ⟨x, y, trace, ⟨first.native_execution ok.live, ok⟩, ⟨second.native_execution good.live, good⟩⟩

variable {t : State} {other : ByteArray}

theorem ExpandSite.public (l : ExpandSite layout s u secret) (k : ExpandSite layout t v other)
    (p : Public s t) :
    ExpandPublic (expansion u) (expansion v)
      (keyList (inputs s) secret) (context (inputs s))
      (keyList (inputs t) other) (context (inputs t)) 32 32 := by
  have place : expansion u = expansion v := by
    rw [l.placement, k.placement, p.workspace]
    simp only [expansion, expandBuffers, l.stack, k.stack, p.frame]
  rw [place]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · exact (prk_size _ _).trans (prk_size _ _).symm
  · exact (info_size _ _).trans (info_size _ _).symm

theorem Success.expand_pair {l : Resources layout s} {k : Resources layout t}
    (one : Success l u) (two : Success k v) (p : Public s t) :
    ∃ x y events, PairedRun ((one.expandReady.dispatch l.geometry layout).invocation l.geometry l.grants l.hash) x events ∧
      PairedRun ((two.expandReady.dispatch k.geometry layout).invocation k.geometry k.grants k.hash) y events := by
  have first := one.expandReady.dispatch l.geometry layout
  have second := two.expandReady.dispatch k.geometry layout
  apply paired (p.hashBase layout) (first.public second p)
  · exact first.stack.trans (p.frame.trans second.stack.symm)
  · exact first.link.trans ((show Setup.expand.link s = Setup.expand.link t by
      unfold Setup.link; rw [p.pc]).trans second.link.symm)

end Discv5.DeriveKeys.ARM64
