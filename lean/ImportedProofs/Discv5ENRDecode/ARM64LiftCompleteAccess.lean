import ImportedProofs.Discv5ENRDecode.ARM64LiftReturnAccess
import ImportedProofs.Secp256k1LiftX.ARM64.Determinism

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canRead)
open Discv5.Imported.Secp256k1LiftX
open Discv5.Imported.Secp256k1LiftX.ARM64

private theorem frameExitAccess {s out : State} (entry : PrefixEntry s)
    (sp : out.sp = s.sp - 288#64) (memory : out.mem = Crypto.HMACSHA256.ARM64.frameMem s 96#64) :
    ExitAccess out := by
  have frame : out.sp + 192#64 = s.sp - 96#64 := by rw [sp]; bv_omega
  constructor
  · rw [frame]
    exact entry.stackWrites.frameAligned
  · intro i
    rw [memory, frame]
    exact writeWords_canRead _ _ _ _ _ _ (entry.stackReads i)

attribute [local irreducible] afterTag afterCoordinate afterSquareGate CheckedTrace.events CheckedTrace.output

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem liftReadyExecution {s : State} (entry : LiftEntry s) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) (input : availableSpan paint known (s.readReg64 .x1) 33)
    (image : availableSpan paint known s.pc (exponentOffset + 32)) :
    ∃ events out, LinkedExecution (images s.pc) s events out ∧ out.pc = s.readReg64 .lr ∧
      out.status = .Running ∧ ReplayReady paint known (events.map observationAccesses) ∧
      (out.readReg64 .x0 = 0#64 → ∀ i < 96, replayWritten known (events.map observationAccesses)
        (s.readReg64 .x0 + BitVec.ofNat 64 i)) := by
  cases h : liftX (originalTag s).toNat (originalX s) with
  | some point =>
    obtain ⟨trace, path, _, _⟩ := accepted_lift_exact entry point h
    have resources := liftAcceptedReady entry trace paint known input image
    exact ⟨_, _, path, trace.final.pc, trace.final.status, resources.1, fun _ => resources.2⟩
  | none =>
    let tagTrace := decodedEvents Block.tag.ops s
    let coordTrace := decodedEvents Block.coordinate.ops (afterTag s)
    let pre := entry.entryGeometry.prefix
    have tagReady : ReplayReady paint known (tagTrace.map observationAccesses) := liftTagAccess pre paint known (by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using input 0 (by decide))
    have tagOut := tag_outcome s pre
    by_cases tag : originalTag s = 2#8 ∨ originalTag s = 3#8
    · by_cases range : originalX s < prime
      · have anyTag : (originalTag s).toNat = 2 ∨ (originalTag s).toNat = 3 := by
          rcases tag with two | three
          · exact .inl (congrArg BitVec.toNat two)
          · exact .inr (congrArg BitVec.toNat three)
        have nonsquare : rootCandidate (originalX s) ^ 2 % prime ≠ rhs (originalX s) := by
          intro root
          simp only [liftX, if_pos (And.intro anyTag range), if_pos root] at h
          contradiction
        obtain ⟨trace, bodyPath, _, body⟩ := checked_body_exact entry tag range
        let gate := trace.output
        let test := decodedEvents Block.checkRoot.ops gate
        let fullBody := trace.events
        have checked := body.gate
        have removed := nonsquare_suffix checked body.saves (bodyPath.keeps_code (entry.code .lift))
          (fun isSquare => nonsquare (body.agrees.mp isSquare))
        obtain ⟨bodyReady, _, rhsReady, _, squareReady⟩ := liftCheckedBodyReady entry trace paint known input image
        have slots := squareSlotAddress s gate body.resources.registers
        have rootReady := liftSquareCheckReady gate paint (replayWritten known (fullBody.map observationAccesses))
          (slots.1 ▸ (fun i small _ => squareReady i small)) (slots.2 ▸ (fun i small _ => rhsReady i small))
        have exit : ExitAccess (afterSquareGate gate) := by
          constructor
          · rw [checked.stack]
            exact body.saves.access.aligned
          · intro i
            rw [checked.memory, checked.stack]
            exact body.saves.access.readable i
        have restore := liftRestoreReady s (afterSquareGate gate) pre.stackWrites exit
          (checked.stack.trans body.saves.stack) (fullBody ++ test)
          (fun e mem => List.mem_append_left test (liftBodyEntryEvents trace e mem)) paint known
        refine ⟨_, _, bodyPath.append removed.execution, removed.pc, removed.status, ?_, ?_⟩
        · change ReplayReady paint known ((fullBody ++ (test ++ _)).map observationAccesses)
          rw [← List.append_assoc, List.map_append, replayReady_append]
          refine ⟨?_, restore⟩
          rw [List.map_append, replayReady_append]
          exact ⟨bodyReady, rootReady⟩
        · rw [removed.result]
          exact fun impossible => (by decide : (5#64 : BitVec 64) ≠ 0#64) impossible |>.elim
      · have rejected := invalid_range_from_entry entry.entryGeometry entry.modulusResources tag (Nat.le_of_not_gt range)
        obtain ⟨pool, _⟩ := entry.modulusResources.rangeResources entry.entryGeometry
        have decision := coordinate_decision (afterTag s) entry.entryGeometry.coordinateGrant pool
        have sp : (afterCoordinate s).sp = s.sp - 288#64 := by
          unfold afterCoordinate
          exact decision.stack.trans tagOut.stack
        have memory : (afterCoordinate s).mem = Crypto.HMACSHA256.ARM64.frameMem s 96#64 := by
          unfold afterCoordinate
          exact decision.memory.trans tagOut.memory
        have coordinate : availableSpan paint known (s.readReg64 .x1 + 1#64) 32 :=
          availableSpan_slice input 1 32 (by decide)
        have table : availableSpan paint known (s.pc + BitVec.ofNat 64 modulusOffset) 32 :=
          availableSpan_slice image modulusOffset 32 (by decide +kernel)
        have coordReady := liftCoordinateAccess pre entry.entryGeometry.coordinateGrant paint
          (replayWritten known (tagTrace.map observationAccesses)) (availableSpan_after coordinate _)
          (availableSpan_after table _)
        have restore := liftRestoreReady s (afterCoordinate s) pre.stackWrites
          (frameExitAccess pre sp memory) sp (tagTrace ++ coordTrace)
          (fun e member => List.mem_append_left coordTrace member) paint known
        refine ⟨_, _, rejected.native, rejected.returned.pc, rejected.returned.live, ?_, ?_⟩
        · change ReplayReady paint known ((tagTrace ++ coordTrace ++ _).map observationAccesses)
          rw [List.map_append, replayReady_append]
          refine ⟨?_, restore⟩
          rw [List.map_append, replayReady_append]
          exact ⟨tagReady, coordReady⟩
        · rw [rejected.returned.status]
          exact fun impossible => (by decide : (5#64 : BitVec 64) ≠ 0#64) impossible |>.elim
    · have rejected := invalid_tag_replay s pre
        (show rejectedTag s from ⟨fun h => tag (.inl h), fun h => tag (.inr h)⟩)
      have restore := liftRestoreReady s (afterTag s) pre.stackWrites
        (frameExitAccess pre tagOut.stack tagOut.memory) tagOut.stack tagTrace (fun _ => id) paint known
      refine ⟨_, _, rejected.native, rejected.returned.pc, rejected.returned.live, ?_, ?_⟩
      · change ReplayReady paint known ((tagTrace ++ _).map observationAccesses)
        rw [List.map_append, replayReady_append]
        exact ⟨tagReady, restore⟩
      · rw [rejected.returned.status]
        exact fun impossible => (by decide : (5#64 : BitVec 64) ≠ 0#64) impossible |>.elim

private theorem matchedFetch {a b : Program} {s : State} {u v : Instr}
    (left : a.fetchMem s.mem s.pc = some u) (right : b.fetchMem s.mem s.pc = some v) :
    u = v := by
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

theorem linkedReturnUnique {Routine : Type} {imageAt : Routine → Program} {s t u : State}
    {left right : List InstructionObservation} {target : BitVec 64}
    (one : LinkedExecution imageAt s left t) (two : LinkedExecution imageAt s right u)
    (completeOne : t.pc = target) (completeTwo : u.pc = target)
    (outside : ∀ routine, (imageAt routine).fetch target = none) :
    left = right ∧ t = u := by
  induction one generalizing right u with
  | nil initial status =>
    cases two with
    | nil => exact ⟨rfl, rfl⟩
    | @step _ _ _ routine _ _ _ site _ _ =>
      rw [completeOne, outside routine] at site
      contradiction
  | @step initial final op routine tail allowed running site fetched rest ih =>
    cases two with
    | nil =>
      rw [completeTwo, outside routine] at site
      contradiction
    | @step _ _ op₂ _ _ _ _ _ fetched₂ rest₂ =>
      obtain rfl := matchedFetch fetched fetched₂
      obtain ⟨traces, state⟩ := ih rest₂ completeOne completeTwo
      exact ⟨congrArg _ traces, state⟩

theorem liftRetirementReady {s out : State} {events : List InstructionObservation}
    (entry : LiftEntry s) (path : LinkedExecution (images s.pc) s events out)
    (returned : out.pc = s.readReg64 .lr)
    (outside : ∀ routine, (images s.pc routine).fetch (s.readReg64 .lr) = none)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (input : availableSpan paint known (s.readReg64 .x1) 33)
    (image : availableSpan paint known s.pc (exponentOffset + 32)) :
    ReplayReady paint known (events.map observationAccesses) ∧
    (out.readReg64 .x0 = 0#64 → ∀ i < 96, replayWritten known (events.map observationAccesses)
      (s.readReg64 .x0 + BitVec.ofNat 64 i)) := by
  obtain ⟨other, t, exactPath, pc, _, ready, published⟩ := liftReadyExecution entry paint known input image
  obtain ⟨rfl, rfl⟩ := linkedReturnUnique path exactPath returned pc outside
  exact ⟨ready, published⟩

end Discv5.ENRDecode.ARM64
