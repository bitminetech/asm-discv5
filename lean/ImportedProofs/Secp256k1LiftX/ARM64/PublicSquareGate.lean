import ImportedProofs.Secp256k1LiftX.ARM64.PublicBody
import ImportedProofs.Secp256k1LiftX.ARM64.PublicRejectRange

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (PublicFlow operations fixedRegisters paired_flow)

private def scanFlow : PublicFlow :=
  ((compareSquare.take 5).map fun op => (op, [15#5])) ++ fixedRegisters [] (compareSquare.drop 5)

private theorem scan_eq : operations scanFlow = compareSquare := rfl

private theorem scan_checked (initial : State) {s : State} (fields : FieldResources initial s) :
    SquareScan s (runDecoded compareSquare s) := by
  have lhs := fields.readSlot .scratch
  have rhs := fields.readSlot .radicand
  have left : (LimbSlot.scratch.region initial).base = s.sp + 96#64 := by
    rw [fields.registers.stack]
    change initial.sp - 448#64 + 256#64 = initial.sp - 288#64 + 96#64
    bv_omega
  have right : (LimbSlot.radicand.region initial).base = s.sp + 32#64 := by
    rw [fields.registers.stack]
    change initial.sp - 448#64 + 192#64 = initial.sp - 288#64 + 32#64
    bv_omega
  rw [left] at lhs
  rw [right] at rhs
  exact scan_square s lhs rhs

theorem WrapperPublic.gate_events {s t a b : State} (shared : WrapperPublic s t)
    (left : CheckedBody s a) (right : CheckedBody t b)
    (locA : a.pc = s.pc + 0xfc#64) (locB : b.pc = t.pc + 0xfc#64)
    (liveA : a.status = .Running) (liveB : b.status = .Running) :
    decodedEvents Block.checkRoot.ops a = decodedEvents Block.checkRoot.ops b := by
  have loc := locA.trans ((congrArg (· + 0xfc#64) shared.pc).trans locB.symm)
  have aScan := scan_checked s left.resources
  have bScan := scan_checked t right.resources
  have sp := (shared.at_field loc left.resources.registers right.resources.registers).sp
  have start : PublicRegisters [] a b := ⟨loc, sp, fun _ h => (List.not_mem_nil h).elim⟩
  obtain ⟨scanTrace, _⟩ := paired_flow scanFlow start (fun h => by cases h)
    (by decide +kernel) (scan_eq.symm ▸ aScan.live.trans liveA) (scan_eq.symm ▸ bScan.live.trans liveB)
  have sameGate : matchingSquare a ↔ matchingSquare b :=
    left.agrees.trans (shared.coordinate ▸ right.agrees.symm)
  have pc : (afterSquareGate a).pc = (afterSquareGate b).pc := by
    rw [left.gate.pc, right.gate.pc, shared.pc]
    by_cases isSquare : matchingSquare a
    · rw [if_pos isSquare, if_pos (sameGate.mp isSquare)]
    · rw [if_neg isSquare, if_neg (fun h => isSquare (sameGate.mpr h))]
  have stack : (afterSquareGate a).sp = (afterSquareGate b).sp := by
    rw [left.gate.stack, right.gate.stack, sp]
  have done (u : State) : execute rejectSquare (runDecoded compareSquare u) = afterSquareGate u := by
    change runDecoded [rejectSquare] (runDecoded compareSquare u) = _
    rw [← run_append, ← root_check_code, afterSquareGate]
  have last : instructionObservation rejectSquare (runDecoded compareSquare a) =
      instructionObservation rejectSquare (runDecoded compareSquare b) := by
    change (⟨(runDecoded compareSquare a).pc, (execute rejectSquare (runDecoded compareSquare a)).pc,
      (runDecoded compareSquare a).sp, (execute rejectSquare (runDecoded compareSquare a)).sp, []⟩ :
      InstructionObservation) =
      ⟨(runDecoded compareSquare b).pc, (execute rejectSquare (runDecoded compareSquare b)).pc,
        (runDecoded compareSquare b).sp, (execute rejectSquare (runDecoded compareSquare b)).sp, []⟩
    have prePC : (runDecoded compareSquare a).pc = (runDecoded compareSquare b).pc :=
      aScan.pc.trans ((congrArg (· + 56#64) loc).trans bScan.pc.symm)
    have preSP : (runDecoded compareSquare a).sp = (runDecoded compareSquare b).sp :=
      aScan.stack.trans (sp.trans bScan.stack.symm)
    rw [done, done, prePC, preSP, pc, stack]
  rw [root_check_code, decodedEvents_append, decodedEvents_append]
  exact congrArg₂ List.append (scan_eq ▸ scanTrace) (congrArg List.singleton last)

theorem gate_exit_access {base : Word} {s a : State} (gate : RootChecked base a)
    (saved : SavedEntry s a) : ExitAccess (afterSquareGate a) := by
  constructor
  · rw [gate.stack]
    exact saved.access.aligned
  · intro i
    rw [gate.stack, gate.memory]
    exact saved.access.readable i

private theorem WrapperPublic.nonsquare_suffix_events {s t a b : State} (shared : WrapperPublic s t)
    (left : CheckedBody s a) (right : CheckedBody t b)
    (locA : a.pc = s.pc + 0xfc#64) (locB : b.pc = t.pc + 0xfc#64)
    (liveA : a.status = .Running) (liveB : b.status = .Running)
    (noA : ¬ matchingSquare a) (noB : ¬ matchingSquare b)
    (retA : NonsquareReturned s.pc s a) (retB : NonsquareReturned t.pc t b) :
    decodedEvents Block.checkRoot.ops a ++ decodedEvents Block.leave.ops (afterSquareGate a) =
      decodedEvents Block.checkRoot.ops b ++ decodedEvents Block.leave.ops (afterSquareGate b) := by
  have loc : (afterSquareGate a).pc = (afterSquareGate b).pc := by
    rw [left.gate.pc, right.gate.pc, if_neg noA, if_neg noB, shared.pc]
  have sp : (afterSquareGate a).sp = (afterSquareGate b).sp := by
    rw [left.gate.stack, right.gate.stack, left.saves.stack, right.saves.stack, shared.sp]
  exact congrArg₂ List.append (shared.gate_events left right locA locB liveA liveB)
    (exit_public loc sp (gate_exit_access left.gate left.saves) (gate_exit_access right.gate right.saves)
      (retA.pc.trans (shared.link.trans retB.pc.symm)))

/-- Full in-range nonsquare rejection exposes equal traces in arbitrary
    independently permitted environments. -/
theorem WrapperPublic.nonsquare_schedule {s t : State} (shared : WrapperPublic s t)
    (hs : LiftEntry s) (ht : LiftEntry t) (tag : originalTag s = 2#8 ∨ originalTag s = 3#8)
    (valid : originalX s < prime) (nonsquare : rootCandidate (originalX s) ^ 2 % prime ≠ rhs (originalX s))
    (envS : BorrowEnvironment (wrapperScope s) (fun _ => True))
    (envT : BorrowEnvironment (wrapperScope t) (fun _ => True)) (tickS tickT : Nat) :
    ∃ events outS outT instructions,
      LinkedSchedule (images s.pc) envS tickS s events outS ∧
      LinkedSchedule (images t.pc) envT tickT t events outT ∧
      outS.pc = s.readReg64 .lr ∧ outT.pc = t.readReg64 .lr ∧ instructions = events.length := by
  have left := hs.wrapper_view
  have right := ht.wrapper_view
  have view : WrapperPublic (wrapperView s) (wrapperView t) :=
    ⟨shared.pc, shared.sp, shared.resultAddress, shared.pointAddress, shared.link, shared.tag, shared.coordinate⟩
  obtain ⟨a, walkA, _, checkA⟩ := checked_body_exact left tag valid
  obtain ⟨b, walkB, _, checkB⟩ := checked_body_exact right
    (view.tag ▸ tag) (view.coordinate ▸ valid)
  have noA : ¬ matchingSquare a.output := fun yes => nonsquare (checkA.agrees.mp yes)
  have noB : ¬ matchingSquare b.output := fun yes => nonsquare (view.coordinate.symm ▸ checkB.agrees.mp yes)
  have endA := nonsquare_suffix checkA.gate checkA.saves (walkA.keeps_code (left.code .lift)) noA
  have endB := nonsquare_suffix checkB.gate checkB.saves (walkB.keeps_code (right.code .lift)) noB
  have common := congrArg₂ (fun x y => x ++ y) (view.checked_events left right tag valid a b)
    (view.nonsquare_suffix_events checkA checkB a.squared.pc b.squared.pc
      a.squared.live b.squared.live noA noB endA endB)
  obtain ⟨outS, runS, retS⟩ := hs.schedule_view (walkA.append endA.execution) endA.pc envS tickS
  obtain ⟨outT, runT, retT⟩ := ht.schedule_view (walkB.append endB.execution) endB.pc envT tickT
  change a.events ++ (decodedEvents Block.checkRoot.ops a.output ++
      decodedEvents Block.leave.ops (afterSquareGate a.output)) =
    b.events ++ (decodedEvents Block.checkRoot.ops b.output ++
      decodedEvents Block.leave.ops (afterSquareGate b.output)) at common
  rw [← common] at runT
  exact ⟨_, outS, outT, _, runS, runT, retS, retT, rfl⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
