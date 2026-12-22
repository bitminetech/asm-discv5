import ImportedProofs.Discv5ENRDecode.ARM64CurvePlan
import ImportedProofs.Discv5ENRDecode.ARM64CurveReads
import ImportedProofs.Discv5ENRDecode.ARM64CurveStores

namespace Discv5.ENRDecode.ARM64.Curve

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Secp256k1.LiftX Crypto.Secp256k1.LiftX.ARM64

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {b : BitVec 64} {s u v : State} {paint : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation} {i : CallIndex}

variable {held : List Slot}

theorem Supply.block {p : Phase} {next : Nat} (h : Supply paint known b s held)
    (ready : ∀ q ∈ readSlots (.block p next), q ∈ held)
    (pos : PhaseAt b s p next u) :
    ReplayReady paint known ((phaseTrace p u).map observationAccesses) ∧
    Supply paint (after known (phaseTrace p u)) b s (writeSlots (.block p next) ++ held) := by
  have stack := pos.regs.stack
  have dst := pos.regs.output
  cases p with
  | root =>
    refine ⟨liftSquareCheckReady u paint known ?_ ?_,h.advance (by simp [writeSlots])⟩
    · rw [stack]
      exact h.haveSlot .temporary (ready _ (by simp [readSlots]))
    · rw [stack]
      exact h.haveSlot .rightSide (ready _ (by simp [readSlots]))
  | parity =>
    refine ⟨parityReadReady u paint known ?_,h.advance (by simp [writeSlots])⟩
    rw [stack]
    exact fun j fit => h.haveSlot .temporary (ready _ (by simp [readSlots])) j (by omega)
  | success =>
    refine ⟨keccakReadyNoReads ?_,h.advance (by simp [writeSlots])⟩
    exact wrapperNoRead_events (ops := phaseCode .success) (by decide +kernel) _
  | init one =>
    cases one with
    | false =>
      obtain ⟨ok,written⟩ := liftLocalStoreAccess .zero u paint known
      rw [stack] at written
      refine ⟨ok,h.advance ?_⟩
      intro q hit
      obtain rfl := List.mem_singleton.mp hit
      exact fun j hj _ => written j hj
    | true =>
      obtain ⟨ok,written⟩ := liftLocalStoreAccess .one u paint known
      rw [stack] at written
      refine ⟨ok,h.advance ?_⟩
      intro q hit
      obtain rfl := List.mem_singleton.mp hit
      exact fun j hj _ => written j hj
  | copy y =>
    cases y with
    | false =>
      have source : availableSpan paint known (u.readReg64 .x28 + 40#64) 32 := by
        rw [pos.regs.pool]
        exact take_span h.table 40 32 (by decide)
      obtain ⟨ok,written⟩ := powCopyReady u .x19 .x28 64 40 (by decide) paint known source
      rw [dst] at written
      refine ⟨ok,h.advance ?_⟩
      intro q hit
      obtain rfl := List.mem_singleton.mp hit
      exact fun j hj _ => written j hj
    | true =>
      have source : availableSpan paint known (u.sp + 64#64) 32 := by
        rw [stack]
        exact h.haveSlot .localY (ready _ (by simp [readSlots]))
      obtain ⟨ok,written⟩ := powCopyReady u .x19 .sp 32 64 (by decide) paint known source
      rw [dst] at written
      refine ⟨ok,h.advance ?_⟩
      intro q hit
      obtain rfl := List.mem_singleton.mp hit
      exact fun j hj _ => written j hj

theorem Supply.recorded {steps : List Action} (h : Supply paint known b s held)
    (route : Recorded b s steps es) (ok : checked held steps = true) :
    ReplayReady paint known (es.map observationAccesses) ∧
    Supply paint (after known es) b s (finishSlots held steps) := by
  induction route generalizing known held with
  | nil => exact ⟨trivial,h⟩
  | @cons act acts first rest head _ ih =>
    simp only [checked,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    have front : ReplayReady paint known (first.map observationAccesses) ∧
        Supply paint (after known first) b s (writeSlots act ++ held) := by
      cases act with
      | call j => exact h.call ok.1 head
      | block p next =>
        obtain ⟨u,pos,rfl⟩ := head
        exact h.block ok.1 pos
    obtain ⟨safe,supplied⟩ := ih front.2 ok.2
    unfold after
    rw [List.map_append,replayReady_append,replayWritten_append]
    exact ⟨⟨front.1,safe⟩,supplied⟩

end Discv5.ENRDecode.ARM64.Curve
