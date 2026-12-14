import ImportedProofs.Discv5ENRDecode.ARM64KeccakReplay
import Proofs.Keccak256.ARM64Permutation

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (roundCode RoundAccess TableAccess runRoundCode)

set_option maxRecDepth 32768
set_option maxHeartbeats 13000000

def keccakFrameSpan (off : BitVec 64) (width : Nat) : List (BitVec 64) :=
  (List.range width).map (fun i => off + BitVec.ofNat 64 i)

private def roundStack : Instr → List (BitVec 64) × List (BitVec 64)
  | .ldr .W64 .X64 false _ (.Offset .sp off) => (keccakFrameSpan off 8, [])
  | .ldp .W64 false _ _ (.Offset .sp off) => (keccakFrameSpan off 8 ++ keccakFrameSpan (off + 8#64) 8, [])
  | .str .X64 _ (.Offset .sp off) => ([], keccakFrameSpan off 8)
  | _ => ([], [])

private def initializationCheck (initialized : List (BitVec 64)) : List Instr → Bool
  | [] => true
  | op :: rest =>
      let (loads, stores) := roundStack op
      loads.all initialized.contains && initializationCheck (stores ++ initialized) rest

/-- Every stack byte consumed by the checked 299-instruction Keccak round
is a lane byte or is initialized earlier in that same round. -/
theorem keccakRoundInitialization :
    (roundCode.map (initializationCheck (keccakFrameSpan 0 200))).getD false = true := by
  decide +kernel

private def roundStraight : Instr → Bool
  | .ldr .W64 .X64 false (.gpr _) (.Offset .sp _) => true
  | .ldr .W64 .X64 false (.gpr _) (.PostIndex (.gpr _) _) => true
  | .ldp .W64 false (.gpr _) (.gpr _) (.Offset .sp _) => true
  | .str .X64 _ (.Offset .sp _) => true
  | .extr .W64 (.gpr _) _ _ _ => true
  | .logicalShift .W64 _ (.gpr _) _ _ _ _ => true
  | _ => false

def externalRoundLoad : Instr → Bool
  | .ldr .W64 .X64 false (.gpr _) (.PostIndex (.gpr _) _) => true
  | _ => false

private theorem roundStraight_checked : (roundCode.map (·.all roundStraight)).getD false = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
private theorem roundStackAfter (s : State) (op : Instr) (allowed : roundStraight op = true) :
    (replayExec op s).sp = s.sp := by
  cases op <;> try simp only [roundStraight, Bool.false_eq_true] at allowed
  case ldr w size signed dst mode =>
    cases w <;> cases size <;> cases signed <;> cases dst <;> cases mode <;>
      try simp only [roundStraight, Bool.false_eq_true] at allowed
    all_goals
      rename_i x _
      cases x <;> try simp only [roundStraight, Bool.false_eq_true] at allowed
    all_goals
      unfold replayExec execInstWithSvc execLdr
      dsimp only [evalAddrMode]
      split <;> try rfl
      split <;> rfl
  case ldp w signed first last mode =>
    cases w <;> cases signed <;> cases first <;> cases last <;> cases mode <;>
      try simp only [roundStraight, Bool.false_eq_true] at allowed
    all_goals
      rename_i x _
      cases x <;> try simp only [roundStraight, Bool.false_eq_true] at allowed
    all_goals
      unfold replayExec execInstWithSvc execLdp
      simp only [evalAddrMode, Bool.false_eq_true, if_false]
      split <;> try rfl
      split <;> rfl
  case str size src mode =>
    cases size <;> cases mode <;> try simp only [roundStraight, Bool.false_eq_true] at allowed
    all_goals
      rename_i x _
      cases x <;> try simp only [roundStraight, Bool.false_eq_true] at allowed
    unfold replayExec execInstWithSvc execStr
    dsimp only [evalAddrMode]
    split <;> try rfl
    split <;> rfl
  case extr w dst lhs rhs amount =>
    cases w <;> cases dst <;> try simp only [roundStraight, Bool.false_eq_true] at allowed
    unfold replayExec execInstWithSvc
    rfl
  case logicalShift w kind dst lhs rhs shift count =>
    cases w <;> cases dst <;> try simp only [roundStraight, Bool.false_eq_true] at allowed
    cases kind <;> rfl

set_option linter.unusedSimpArgs false in
private theorem projectedRound (s : State) (op : Instr) (allowed : roundStraight op = true) :
    ((externalRoundLoad op = false) →
      (observationAccesses (instructionObservation op s)).reads =
        (roundStack op).1.map (s.sp + ·)) ∧
    (observationAccesses (instructionObservation op s)).writes =
      (roundStack op).2.map (s.sp + ·) := by
  cases op <;> try simp only [roundStraight, Bool.false_eq_true] at allowed
  case ldr w size signed dst mode =>
    cases w <;> cases size <;> cases signed <;> cases dst <;> cases mode <;>
      try simp only [roundStraight, Bool.false_eq_true] at allowed
    all_goals
      rename_i x _
      cases x <;> try simp only [roundStraight, Bool.false_eq_true] at allowed
    all_goals
      simp [externalRoundLoad, roundStack, observationAccesses, instructionObservation, dataAccesses,
        evalAddrMode, keccakFrameSpan, accessBytes, List.map_map, BitVec.add_assoc, State.readReg64]
  case ldp w signed first last mode =>
    cases w <;> cases signed <;> cases first <;> cases last <;> cases mode <;>
      try simp only [roundStraight, Bool.false_eq_true] at allowed
    all_goals
      rename_i x _
      cases x <;> try simp only [roundStraight, Bool.false_eq_true] at allowed
    simp [externalRoundLoad, roundStack, observationAccesses, instructionObservation, dataAccesses,
      evalAddrMode, keccakFrameSpan, accessBytes, List.map_append, List.map_map, BitVec.add_assoc, State.readReg64]; rfl
  case str size src mode =>
    cases size <;> cases mode <;> try simp only [roundStraight, Bool.false_eq_true] at allowed
    all_goals
      rename_i x _
      cases x <;> try simp only [roundStraight, Bool.false_eq_true] at allowed
    simp [externalRoundLoad, roundStack, observationAccesses, instructionObservation, dataAccesses,
      evalAddrMode, keccakFrameSpan, accessBytes, List.map_map, BitVec.add_assoc, State.readReg64]
  case extr w dst lhs rhs amount => exact ⟨fun _ => rfl, rfl⟩
  case logicalShift w kind dst lhs rhs shift count => exact ⟨fun _ => rfl, rfl⟩

private theorem roundReady {base : BitVec 64} {code : List Instr} {events : List InstructionObservation}
    {s out : State} (path : Crypto.Keccak256.ARM64.Execution base s code events out)
    (allowed : code.all roundStraight = true) (paint : BitVec 64 → Bool) :
    ∀ (known : BitVec 64 → Prop) (initialized : List (BitVec 64)),
      initializationCheck initialized code = true →
      (∀ off ∈ initialized, known (s.sp + off)) →
      (∀ pair ∈ code.zip events, externalRoundLoad pair.1 = true →
        ∀ a ∈ (observationAccesses pair.2).reads, paint a = true → known a) →
      ReplayReady paint known (events.map observationAccesses) := by
  induction path with
  | nil =>
      intro _ _ _ _ _
      trivial
  | @step cpu final i code events running fetched tail ih =>
      intro known initialized checked prior external
      simp only [List.all_cons, Bool.and_eq_true] at allowed
      simp only [initializationCheck, Bool.and_eq_true] at checked
      have data := projectedRound cpu i allowed.1
      have stable := roundStackAfter cpu i allowed.1
      simp only [List.map_cons]
      refine ⟨?_, ih allowed.2 _ _ checked.2 ?_ ?_⟩
      · intro a read painted
        cases choice : externalRoundLoad i with
        | true => exact external _ List.mem_cons_self choice a read painted
        | false =>
            rw [data.1 choice] at read
            obtain ⟨off, listed, rfl⟩ := List.mem_map.mp read
            exact prior off (by simpa using (List.all_eq_true.mp checked.1 off listed))
      · intro off marked
        change Written known (observationAccesses (instructionObservation i cpu))
          ((replayExec i cpu).sp + off)
        rw [stable]
        rcases List.mem_append.mp marked with stored | already
        · exact .inr (data.2.symm ▸ List.mem_map_of_mem stored)
        · exact .inl (prior off already)
      · intro pair included load a read painted
        exact .inl (external pair (List.mem_cons_of_mem _ included) load a read painted)

/-- The only remaining per-round read grant concerns the round-constant load.
All reads from its local frame are justified by the initialized lane area and
the actual stores that precede them in the checked round body. -/
theorem keccakRoundReady {base : BitVec 64} {code : List Instr} {events : List InstructionObservation}
    {s out : State} (path : Crypto.Keccak256.ARM64.Execution base s code events out)
    (decoded : roundCode = some code) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (initialized : ∀ off ∈ keccakFrameSpan 0 200, known (s.sp + off))
    (external : ∀ pair ∈ code.zip events, externalRoundLoad pair.1 = true →
      ∀ a ∈ (observationAccesses pair.2).reads, paint a = true → known a) :
    ReplayReady paint known (events.map observationAccesses) := by
  have allowed := roundStraight_checked
  have checked := keccakRoundInitialization
  rw [decoded] at allowed checked
  exact roundReady path allowed paint known _ checked initialized external


end Discv5.ENRDecode.ARM64
