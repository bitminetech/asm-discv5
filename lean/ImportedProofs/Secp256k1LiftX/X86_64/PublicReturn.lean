import ImportedProofs.Secp256k1LiftX.X86_64.FinishPublic
import ImportedProofs.Secp256k1LiftX.X86_64.Schedule
import ImportedProofs.Secp256k1LiftX.X86_64.Determinism

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (ParentBorrow restrictAuthority restrict_authority_within)

theorem PublicInputs.refl (s : Cpu) : PublicInputs s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 10000000 in
theorem PublicInputs.serial {s t : Cpu} {a b : Authority} (same : PublicInputs s t)
    (h : Invocation s a) (k : Invocation t b) :
    ∃ events outS outT, LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s events outS ∧
      LinkedReplay (family t.rip) (restrictAuthority (scope t) b) t events outT ∧
      outS.rip = returnPC s ∧ outT.rip = returnPC t ∧ events.length ≤ maxSteps := by
  by_cases tag : recognizedTag (tagByte s)
  · have tagT := same.tag ▸ tag
    by_cases reduced : (coordinate s).value < prime
    · have reducedT := same.x ▸ reduced
      have ready := h.compute_radicand tag reduced
      have peer := k.compute_radicand tagT reducedT
      obtain ⟨p, rootP⟩ := h.compute_square ready
      obtain ⟨q, rootQ⟩ := k.compute_square peer
      by_cases ok : squareMatches (coordinate s).value
      · have okT := same.x ▸ ok
        obtain ⟨u, decodedP⟩ := h.decode_y rootP ok
        obtain ⟨v, decodedQ⟩ := k.decode_y rootQ okT
        obtain ⟨w, selectedP⟩ := h.select_y decodedP
        obtain ⟨z, selectedQ⟩ := k.select_y decodedQ
        have finalP := h.publish_point selectedP
        have finalQ := k.publish_point selectedQ
        obtain ⟨c, replayP, _⟩ := finalP.trace
        obtain ⟨d, replayQ, _⟩ := finalQ.trace
        have chosen := same.selected_trace h k tag reduced ok okT ready peer rootP rootQ selectedP selectedQ c d
        have head := publish_public (same.locations selectedP.context selectedQ.context
          (by rw [selectedP.pc, selectedQ.pc, same.pc])) selectedP.context.live selectedQ.context.live
        have tail := leave_public (by rw [finalP.pc, finalQ.pc, same.pc])
          ((finalP.context.stack).trans ((congrArg (· - 248#64) same.stack).trans finalQ.context.stack.symm))
          finalP.context.live finalQ.context.live
        obtain ⟨outP, runP⟩ := h.return_from_body finalP.context finalP.pc replayP finalP.frame
        obtain ⟨outQ, runQ⟩ := k.return_from_body finalQ.context finalQ.pc replayQ finalQ.frame
        rw [← chosen, ← head, ← tail] at runQ
        refine ⟨_, _, _, runP, runQ, outP.pc, outQ.pc, ?_⟩
        simpa only [List.length_append, parent_trace_length] using selected_bound c p u
      · have noT := same.x ▸ ok
        obtain ⟨gateP, memP, _⟩ := h.test_square rootP
        obtain ⟨gateQ, memQ, _⟩ := k.test_square rootQ
        obtain ⟨c, replayP⟩ := gateP.trace
        obtain ⟨d, replayQ⟩ := gateQ.trace
        obtain ⟨c', _, ctxP, pcP, expP, squareP⟩ := rootP.trace
        obtain ⟨d', _, ctxQ, pcQ, expQ, squareQ⟩ := rootQ.trace
        have root : rootTrace c = rootTrace d :=
          same.root_trace h k tag reduced ready peer c' d' ctxP ctxQ pcP pcQ expP expQ squareP squareQ
        have square := same.square_trace rootP rootQ gateP.context.live gateQ.context.live
        have pcA := gateP.rejected ok
        have pcB := gateQ.rejected noT
        have tail := leave_public (by rw [pcA, pcB, same.pc])
          (gateP.context.stack.trans ((congrArg (· - 248#64) same.stack).trans gateQ.context.stack.symm))
          gateP.context.live gateQ.context.live
        have frameP (p : Val) (w : ¬(workingStack s).Contains p)
            (o : ¬(outputRegion s).Contains p) := (congrArg (fun m : Mem => m.read p) memP).trans (rootP.frame p w
          (fun hit => o (regionSlice_inside (outputRegion s) 0 32 h.outputRead.extent (by change 32 ≤ 96; decide) p hit)))
        have frameQ (p : Val) (w : ¬(workingStack t).Contains p)
            (o : ¬(outputRegion t).Contains p) := (congrArg (fun m : Mem => m.read p) memQ).trans (rootQ.frame p w
          (fun hit => o (regionSlice_inside (outputRegion t) 0 32 k.outputRead.extent (by change 32 ≤ 96; decide) p hit)))
        obtain ⟨outP, runP⟩ := h.return_from_body gateP.context pcA replayP frameP
        obtain ⟨outQ, runQ⟩ := k.return_from_body gateQ.context pcB replayQ frameQ
        rw [← root, ← square, ← tail] at runQ
        refine ⟨_, _, _, runP, runQ, outP.pc, outQ.pc, ?_⟩
        have budget := root_trace_bound c
        simp only [List.length_append, parent_trace_length, maxSteps]
        omega
    · have outside : prime ≤ (coordinate s).value := Nat.le_of_not_gt reduced
      obtain ⟨pathP, rejectedP⟩ := h.bad_coordinate tag outside
      obtain ⟨pathQ, rejectedQ⟩ := k.bad_coordinate tagT (same.x ▸ outside)
      obtain ⟨pcP, _, _, ctxP, _⟩ := h.run_coordinate tag
      obtain ⟨pcQ, _, _, ctxQ, _⟩ := k.run_coordinate tagT
      have head := same.coordinate_trace h k tag
      have last := leave_public (by rw [pcP, pcQ, same.pc, same.x])
        (ctxP.stack.trans ((congrArg (· - 248#64) same.stack).trans ctxQ.stack.symm)) ctxP.live ctxQ.live
      have traceEq : rangeTrace s = rangeTrace t := by unfold rangeTrace; rw [head, last]
      rw [← traceEq] at pathQ
      refine ⟨_, _, _, pathP, pathQ, rejectedP.pc, rejectedQ.pc, ?_⟩
      simp only [rangeTrace, coordinateTrace, tagTrace, List.length_append, parent_trace_length,
        maxSteps, rootLimit]
      omega
  · have tagT : ¬recognizedTag (tagByte t) := same.tag ▸ tag
    obtain ⟨pathP, rejectedP⟩ := h.bad_tag tag
    obtain ⟨pathQ, rejectedQ⟩ := k.bad_tag tagT
    obtain ⟨pcP, _, ctxP, _⟩ := h.run_tag
    obtain ⟨pcQ, _, ctxQ, _⟩ := k.run_tag
    have head := same.tag_trace h k
    have last := leave_public (by rw [pcP, pcQ, same.pc, same.tag])
      (ctxP.stack.trans ((congrArg (· - 248#64) same.stack).trans ctxQ.stack.symm)) ctxP.live ctxQ.live
    have traceEq : malformedTrace s = malformedTrace t := by unfold malformedTrace; rw [head, last]
    rw [← traceEq] at pathQ
    refine ⟨_, _, _, pathP, pathQ, rejectedP.pc, rejectedQ.pc, ?_⟩
    simp only [malformedTrace, tagTrace, List.length_append, parent_trace_length, maxSteps, rootLimit]
    omega

theorem PublicInputs.scheduled {s t : Cpu} {a b : Authority} {regionS regionT : BorrowScope}
    (same : PublicInputs s t) (h : Invocation s a) (k : Invocation t b)
    (rightsS : ScopedAuthority regionS a) (rightsT : ScopedAuthority regionT b)
    (loanS : ParentBorrow (scope s) regionS) (loanT : ParentBorrow (scope t) regionT)
    (envS : Environment regionS) (envT : Environment regionT) (tickS tickT : Nat) :
    ∃ events outS outT cost,
      LinkedSchedule (family s.rip) a envS tickS s events outS ∧
      LinkedSchedule (family t.rip) b envT tickT t events outT ∧
      outS.rip = returnPC s ∧ outT.rip = returnPC t ∧ cost = events.length ∧ cost ≤ maxSteps ∧
      (∀ observed out, LinkedSchedule (family s.rip) a envS tickS s observed out →
        observed <+: events ∧ (out.rip = returnPC s → observed = events ∧ out = outS)) ∧
      (∀ observed out, LinkedSchedule (family t.rip) b envT tickT t observed out →
        observed <+: events ∧ (out.rip = returnPC t → observed = events ∧ out = outT)) := by
  obtain ⟨events, outS, outT, left, right, pcS, pcT, bound⟩ := same.serial h k
  have left := weaken_replay (restrict_authority_within (scope s) a) left
  have right := weaken_replay (restrict_authority_within (scope t) b) right
  obtain ⟨m, runS, _⟩ := left.scheduled envS rightsS (fun r i hit => loanS.holds _ (h.image_held r i hit))
    tickS s.mem (KeepsBorrowed.refl _ _)
  obtain ⟨n, runT, _⟩ := right.scheduled envT rightsT (fun r i hit => loanT.holds _ (k.image_held r i hit))
    tickT t.mem (KeepsBorrowed.refl _ _)
  exact ⟨events, {outS with mem := m}, {outT with mem := n}, events.length, runS, runT, pcS, pcT, rfl, bound,
    fun _ _ interrupted => schedule_prefix h.image h.returnOutside runS pcS interrupted,
    fun _ _ interrupted => schedule_prefix k.image k.returnOutside runT pcT interrupted⟩

end Discv5.Imported.Secp256k1LiftX.X86_64
