import ImportedProofs.Secp256k1LiftX.ARM64.PublicSquareGate

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (PublicFlow operations fixedRegisters paired_flow)

private theorem WrapperPublic.parity_events {s t : State} (shared : WrapperPublic s t)
    (a : AcceptedTrace s) (b : AcceptedTrace t) :
    parityEvents a.bodyTrace.output = parityEvents b.bodyTrace.output := by
  let u := a.bodyTrace.output
  let v := b.bodyTrace.output
  have gate := shared.gate_events a.body b.body a.bodyTrace.squared.pc b.bodyTrace.squared.pc
    a.bodyTrace.squared.live b.bodyTrace.squared.live
  have loc : (afterSquareGate u).pc = (afterSquareGate v).pc := by
    change (afterSquareGate a.bodyTrace.output).pc = (afterSquareGate b.bodyTrace.output).pc
    rw [a.body.gate.pc, b.body.gate.pc, if_pos a.matched, if_pos b.matched, shared.pc]
  have stack : (afterSquareGate u).sp = (afterSquareGate v).sp := by
    change (afterSquareGate a.bodyTrace.output).sp = (afterSquareGate b.bodyTrace.output).sp
    rw [a.body.gate.stack, b.body.gate.stack, a.body.saves.stack, b.body.saves.stack, shared.sp]
  have store := LocalStore.one.public_events loc stack a.parityStages.stored.live b.parityStages.stored.live
  have conv := shared.field_events (site := .decodeY) (op := .mul) rfl
    a.parityStages.stored.fields b.parityStages.stored.fields a.parityStages.stored.pc b.parityStages.stored.pc
    a.parityStages.stored.live b.parityStages.stored.live (a.parityStages.storedCode _) (b.parityStages.storedCode _)
    a.parityStages.decoded.live b.parityStages.decoded.live
  let l := decodedParity u
  let r := decodedParity v
  have aReady := parity_prepared l a.parityStages.aligned a.parityStages.readable
  have bReady := parity_prepared r b.parityStages.aligned b.parityStages.readable
  have decodePC : l.pc = r.pc := a.parityStages.decoded.pc.trans
    ((congrArg (· + BitVec.ofNat 64 (Call.decodeY.offset + 4)) shared.pc).trans b.parityStages.decoded.pc.symm)
  have decodeSP := (shared.at_field decodePC a.parityStages.decoded.resource.registers
    b.parityStages.decoded.resource.registers).sp
  have ready : PublicRegisters [] l r := ⟨decodePC, decodeSP, fun _ hit => (List.not_mem_nil hit).elim⟩
  have front : decodedEvents readParity l = decodedEvents readParity r :=
    (paired_flow (fixedRegisters [] readParity) ready (fun h => by cases h) (by decide +kernel)
      (aReady.status.trans a.parityStages.decoded.live) (bReady.status.trans b.parityStages.decoded.live)).1
  have branchPC : (afterParity l).pc = (afterParity r).pc := by
    change (afterParity (decodedParity a.bodyTrace.output)).pc =
      (afterParity (decodedParity b.bodyTrace.output)).pc
    rw [a.parity.pc, b.parity.pc, shared.pc, shared.coordinate, shared.tag]
  have branchSP : (afterParity l).sp = (afterParity r).sp :=
    ((shared.at_field branchPC a.parity.fields.registers b.parity.fields.registers).sp)
  have last : instructionObservation parityTest (runDecoded readParity l) =
      instructionObservation parityTest (runDecoded readParity r) := by
    change (⟨(runDecoded readParity l).pc, (afterParity l).pc, (runDecoded readParity l).sp,
      (afterParity l).sp, []⟩ : InstructionObservation) =
      ⟨(runDecoded readParity r).pc, (afterParity r).pc, (runDecoded readParity r).sp, (afterParity r).sp, []⟩
    rw [aReady.pc, bReady.pc, decodePC, aReady.stack, bReady.stack, decodeSP, branchPC, branchSP]
  have storing :
      decodedEvents LocalStore.one.setup (afterSquareGate a.bodyTrace.output) =
      decodedEvents LocalStore.one.setup (afterSquareGate b.bodyTrace.output) := store
  have reading : decodedEvents readParity (decodedParity a.bodyTrace.output) =
      decodedEvents readParity (decodedParity b.bodyTrace.output) := front
  have branched : instructionObservation parityTest (runDecoded readParity (decodedParity a.bodyTrace.output)) =
      instructionObservation parityTest (runDecoded readParity (decodedParity b.bodyTrace.output)) := last
  rw [parityEvents, parityEvents, gate, storing, conv, reading, branched]

private theorem WrapperPublic.sign_events {s t : State} (shared : WrapperPublic s t)
    (a : AcceptedTrace s) (b : AcceptedTrace t) :
    signEvents s (afterParity (decodedParity a.bodyTrace.output)) =
      signEvents t (afterParity (decodedParity b.bodyTrace.output)) := by
  let u := afterParity (decodedParity a.bodyTrace.output)
  let v := afterParity (decodedParity b.bodyTrace.output)
  have sameParity : matchingParity s ↔ matchingParity t := by
    unfold matchingParity
    rw [shared.coordinate, shared.tag]
  by_cases positive : matchingParity s
  · simp only [signEvents, if_pos positive, if_pos (sameParity.mp positive)]
  · have negativeT : ¬ matchingParity t := fun h => positive (sameParity.mpr h)
    have pc : u.pc = v.pc := by
      change (afterParity (decodedParity a.bodyTrace.output)).pc =
        (afterParity (decodedParity b.bodyTrace.output)).pc
      rw [a.parity.pc, b.parity.pc, shared.pc, shared.coordinate, shared.tag]
    have sp := (shared.at_field pc a.parity.fields.registers b.parity.fields.registers).sp
    have za := a.signStages.zeroed positive
    have zb := b.signStages.zeroed negativeT
    have paired :=
      LocalStore.zero.public_events pc sp za.live zb.live
    have neg := shared.field_events (site := .negateY) (op := .sub) rfl za.fields zb.fields za.pc zb.pc
      za.live zb.live (a.signStages.loaded positive) (b.signStages.loaded negativeT)
      (a.signStages.negated positive) (b.signStages.negated negativeT)
    simp only [signEvents, if_neg positive, if_neg negativeT]
    exact congrArg₂ List.append paired neg

private def publishFlow : PublicFlow :=
  fixedRegisters [13#5, 19#5, 28#5] (copyY.take 1) ++
  fixedRegisters [13#5, 14#5, 19#5, 28#5] (copyY.drop 1) ++
  fixedRegisters [13#5, 14#5, 19#5, 28#5] copyZ ++
  fixedRegisters [] (Block.publish.ops.drop 12)

private theorem WrapperPublic.publish_events {s t : State} (shared : WrapperPublic s t)
    (a : AcceptedTrace s) (b : AcceptedTrace t) :
    decodedEvents Block.publish.ops a.finishing ++ decodedEvents Block.leave.ops (afterPublish a.finishing) =
      decodedEvents Block.publish.ops b.finishing ++ decodedEvents Block.leave.ops (afterPublish b.finishing) := by
  have loc : a.finishing.pc = b.finishing.pc :=
    a.corrected.pc.trans ((congrArg (· + 0x188#64) shared.pc).trans b.corrected.pc.symm)
  have publicArgs := shared.at_field loc a.corrected.fields.registers b.corrected.fields.registers
  have registers : PublicRegisters [19#5, 28#5] a.finishing b.finishing := by
    refine ⟨loc, publicArgs.sp, ?_⟩
    intro r used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with h | h <;> subst r
    · exact publicArgs.output
    · exact publicArgs.table
  have copy : decodedEvents Block.publish.ops a.finishing = decodedEvents Block.publish.ops b.finishing :=
    (paired_flow publishFlow registers (fun h => by cases h) (by decide +kernel)
      (a.final.published.status.trans a.corrected.live)
      (b.final.published.status.trans b.corrected.live)).1
  have exitPC : (afterPublish a.finishing).pc = (afterPublish b.finishing).pc :=
    a.final.published.pc.trans ((congrArg (· + 52#64) loc).trans b.final.published.pc.symm)
  have exitSP : (afterPublish a.finishing).sp = (afterPublish b.finishing).sp :=
    a.final.published.stack.trans (publicArgs.sp.trans b.final.published.stack.symm)
  exact congrArg₂ List.append copy (exit_public exitPC exitSP a.final.exitAccess b.final.exitAccess
    (a.final.pc.trans (shared.link.trans b.final.pc.symm)))

theorem WrapperPublic.accepted_events {s t : State} (shared : WrapperPublic s t)
    (hs : LiftEntry s) (ht : LiftEntry t) (tag : originalTag s = 2#8 ∨ originalTag s = 3#8)
    (valid : originalX s < prime) (a : AcceptedTrace s) (b : AcceptedTrace t) : a.events = b.events := by
  rw [AcceptedTrace.events, AcceptedTrace.events, shared.checked_events hs ht tag valid a.bodyTrace b.bodyTrace,
    shared.parity_events a b, shared.sign_events a b, shared.publish_events a b]

theorem WrapperPublic.accepted_schedule {s t : State} (shared : WrapperPublic s t)
    (hs : LiftEntry s) (ht : LiftEntry t) {point : ProjectivePoint}
    (success : liftX (originalTag s).toNat (originalX s) = some point)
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
  have successT : liftX (originalTag (wrapperView t)).toNat (originalX (wrapperView t)) = some point :=
    view.outcome.symm.trans success
  obtain ⟨a, walkA, _, _⟩ := accepted_lift_exact left point success
  obtain ⟨b, walkB, _, _⟩ := accepted_lift_exact right point successT
  have shape : ((originalTag s).toNat = 2 ∨ (originalTag s).toNat = 3) ∧ originalX s < prime := by
    by_contra h
    rw [invalid_encoding _ _ h] at success
    contradiction
  have tag : originalTag s = 2#8 ∨ originalTag s = 3#8 := by
    rcases shape.1 with two | three
    · exact .inl (BitVec.eq_of_toNat_eq two)
    · exact .inr (BitVec.eq_of_toNat_eq three)
  have common := view.accepted_events left right tag shape.2 a b
  obtain ⟨outS, runS, retS⟩ := hs.schedule_view walkA a.final.pc envS tickS
  obtain ⟨outT, runT, retT⟩ := ht.schedule_view walkB b.final.pc envT tickT
  rw [← common] at runT
  exact ⟨_, outS, outT, _, runS, runT, retS, retT, rfl⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
