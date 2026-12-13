import ImportedProofs.Secp256k1PublicKey.X86_64.AffineResources
import ImportedProofs.Secp256k1PublicKey.X86_64.PublicationResources

set_option maxRecDepth 12000

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Secp256k1PointMul.X86_64 (instructionCount)
open Secp256k1PointAffine.X86_64.Bounds (maxSteps)

structure CallResources (base : Val) (a : Authority) (scope : BorrowScope) (s : Cpu) : Prop where
  entry : EntryResources base s a
  stack : StackResources s a
  tables : PreparationResources base s a
  values : PreparationValues base s
  multiply : MulPool base s a
  affine : AffinePool base s a
  output : OutputResources s a
  schedule : ScheduleAuthority base a scope s
  stackText : (fullStack s).Disjoint (text base .wrapper)
  outputBorrow : ∀ p, (outputArea s).Contains p → scope.protected p

set_option maxRecDepth 24000 in
set_option maxHeartbeats 17000000 in
noncomputable def success_stages {base : Val} {a : Authority} {scope : BorrowScope} {s : Cpu}
    (h : CallResources base a scope s) (valid : validScalar (scalarOf s)) :
    SuccessStages base a s (dispatched s) (preparedAt s) (multiplyAt s) := by
  let front := h.entry.dispatch
  obtain ⟨selection, _, selected⟩ := dispatch_replay_traced front
  obtain ⟨apart, copied⟩ := h.tables.authorizes selected valid
  have prep := prepare_effect (dispatched s) selected.live apart
  have data := prepared_inputs h.entry h.tables h.values selected valid prep
  obtain ⟨args, source⟩ := mul_arguments (preparedAt s) prep.live
  have pc : (dispatched s).rip = base + 0x71#64 := by
    unfold scalarOf at valid
    rw [selected.rip, if_pos valid]
  have before : (preparedAt s).rip = base + 0xfd#64 := by
    rw [show (preparedAt s).rip = _ from prep.pc, pc]
    simp [BitVec.add_assoc]
  have atMul : (multiplyAt s).rip = base + BitVec.ofNat 64 mulCall := by
    rw [show (multiplyAt s).rip = _ from args.pc, before]
    simp [mulCall, BitVec.add_assoc]
  have live := args.live.trans prep.live
  have sp := args.stack.trans (prep.stack.trans selected.stack)
  have out := args.output.trans (prep.output.trans selected.output)
  have argsMem : (multiplyAt s).mem = (preparedAt s).mem := args.memory
  have argsSP : (multiplyAt s).regs.get .rsp = (preparedAt s).regs.get .rsp := args.stack
  have dst : (multiplyAt s).regs.get .rdi = (multiplyAt s).regs.get .rsp + 128#64 := by
    rw [argsSP]
    exact args.dst
  have grants := mul_args_grants a (preparedAt s)
  obtain ⟨copiedRun, _⟩ := wrapper_fragment_traced preparations_checked.1 pc
    (selection.keeps_code front.code front.loaded) front.code copied prep.live
  obtain ⟨argsRun, _⟩ := wrapper_fragment_traced preparations_checked.2.2.1 before
    (copiedRun.keeps_code front.code (selection.keeps_code front.code front.loaded))
    front.code grants live
  have loaded := argsRun.keeps_code front.code
    (copiedRun.keeps_code front.code (selection.keeps_code front.code front.loaded))
  have call := mul_branch_effect live atMul h.multiply.target
  let mul := admit_multiply h.stack h.multiply data args source sp call
  refine ⟨apart, copied, grants, ⟨loaded, front.code, call_slot h.stack sp⟩,
    h.multiply.target, h.affine.target, mul.inv, mul.cpu, mul.authority, mul.key,
    mul.generatorValue, ?_, ?_⟩
  · intro t returned
    exact admit_affine h.entry h.stack h.affine h.multiply data args.memory sp dst
      call mul.cpu returned (h.schedule.textValid .wrapper) h.stackText
  · intro t events run returned
    have p : PreparedInputs s (multiplyAt s) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [argsMem, argsSP]; exact data.scalar
      · rw [argsMem, argsSP]; exact data.reduced
      · rw [argsMem, argsSP]; exact data.point
      · intro addr away
        rw [argsMem]
        exact data.localFrame addr away
    exact admit_publication h.entry h.stack h.output p returned sp out (run.keeps_code front.code loaded)

noncomputable def CallResources.outcomes {base : Val} {a : Authority} {scope : BorrowScope} {s : Cpu}
    (h : CallResources base a scope s) : OutcomeAuthority base a scope s := by
  have within (i : Fin 33) : (outputArea s).Contains (outputAddress s i) :=
    caller_region_contains_offset _ h.output.valid _ i.isLt
  refine ⟨h.entry.rejection, h.schedule, fun i => h.outputBorrow _ (within i), ?_, success_stages h⟩
  intro i
  apply caller_outside_delta (savedArea s) h.entry.savedValid
  rw [saved_slice]
  exact fun hit => h.output.stackAway _ ⟨h.stack.inside (by decide : 1216 + 48 ≤ 1264) _ hit, within i⟩

theorem callable {base : Val} {a b : Authority} {s t : Cpu} {scopeS scopeT : BorrowScope}
    (envS : Environment scopeS) (envT : Environment scopeT)
    (h : CallResources base a scopeS s) (j : CallResources base b scopeT t)
    (same : PublicEntry s t) (declassified : validScalar (scalarOf s) ↔ validScalar (scalarOf t))
    (tickS tickT : Nat) :
    ∃ events outS outT answerS answerT,
      ObservableReturn base a envS tickS s outS events ∧ ObservableReturn base b envT tickT t outT events ∧
      events.length ≤ instructionCount + maxSteps + 100 ∧
      ScheduledOutcome s outS answerS ∧ ScheduledOutcome t outT answerT :=
  outcome_pair_scheduled envS envT h.outcomes j.outcomes same declassified tickS tickT

end Discv5.Imported.Secp256k1PublicKey.X86_64
