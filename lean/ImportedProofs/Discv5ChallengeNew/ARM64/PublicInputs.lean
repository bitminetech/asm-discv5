import ImportedProofs.Discv5ChallengeNew.ARM64.Native

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (AccessEvent)

structure PublicTrace where
  instructions : List Word
  accesses : List AccessEvent

def publicTrace (events : List InstructionObservation) : PublicTrace :=
  ⟨events.map InstructionObservation.pc, events.map observedAccessEvent⟩

/-- These fields determine entry geometry and the public shape of the node
lookup. Sender and table identifiers, sequence values, endpoint bytes, clock
value, packet nonce, and random inputs do not need to be equal. -/
structure PublicInputs (s t : State) : Prop where
  instructionBase : s.pc = t.pc
  stack : s.sp = t.sp
  continuation : s.readReg64 .lr = t.readReg64 .lr
  scratchAddress : scratch s = scratch t
  stateAddress : root s = root t
  slot : challenge s = challenge t
  occupied : ∀ i < NodeFind.slotCount,
    (((input s).nodes i).marker != 0#8) = (((input t).nodes i).marker != 0#8)
  matchIndex : matchedSlot s = matchedSlot t

theorem PublicInputs.slotLoan {s t : State} (same : PublicInputs s t) : slotLoan s = slotLoan t := by
  simp only [ARM64.slotLoan, same.slot]

theorem PublicInputs.lookup {s t v w : State} {sha calls}
    (same : PublicInputs s t) (left : Entry s sha calls) (right : Entry t sha calls)
    (a : FindCall s v) (b : FindCall t w) : NodeFind.ARM64.PublicEq v w := by
  refine ⟨a.pc.trans (b.pc.symm ▸ congrArg nodeFindBase same.instructionBase), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change v.sp - 96#64 = w.sp - 96#64
    rw [a.sp, b.sp, same.stack]
  · unfold NodeFind.ARM64.returnPC
    rw [a.link, b.link, same.instructionBase]
  · rw [a.context, b.context, rootAddress, rootAddress, same.scratchAddress]
  · unfold NodeFind.ARM64.needle
    rw [a.senderArg, b.senderArg, senderAddress, senderAddress, same.scratchAddress]
  · rw [a.table left, b.table right, tableAddress, tableAddress, same.stateAddress]
  · intro i bound
    change ((NodeFind.ARM64.slotData v i).marker != 0#8) =
      ((NodeFind.ARM64.slotData w i).marker != 0#8)
    rw [a.marker_same left i bound, b.marker_same right i bound]
    exact same.occupied i bound
  · rw [a.match_same left, b.match_same right, same.matchIndex]

theorem PublicInputs.copy {s t v w : State} {src dst : Crypto.Baseline.Region} {off next : Nat}
    (same : PublicInputs s t) (a : CopyCall s v src off next) (b : CopyCall t w dst off next)
    (source : src = dst) (stack : v.sp = w.sp) : Copy.ARM64.PublicEq v w := by
  subst dst
  refine ⟨?_, ?_, ?_, ?_, stack, ?_⟩
  · rw [a.pc, b.pc, same.instructionBase]
  · unfold Copy.ARM64.destination
    rw [a.destArg, b.destArg, same.slotLoan]
  · unfold Copy.ARM64.source
    rw [a.sourceArg, b.sourceArg]
  · unfold Copy.ARM64.size
    rw [a.size, b.size]
  · unfold Copy.ARM64.continuation
    rw [a.link, b.link, same.instructionBase]

theorem PublicInputs.random {s t v w : State} {off next : Nat}
    (same : PublicInputs s t) (a : RandomCall s v off next) (b : RandomCall t w off next) :
    Random.ARM64.PublicInputs v w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [a.stateArg, b.stateArg, same.stateAddress]
  · rw [a.outputArg, b.outputArg, same.slotLoan]
  · rw [a.sizeArg, b.sizeArg]
  · rw [a.sp, b.sp, same.stack]
  · rw [a.link, b.link, same.instructionBase]

theorem PublicInputs.store {s t v w : State} {seqA seqB : Word}
    (same : PublicInputs s t) (a : StoreCall s v seqA) (b : StoreCall t w seqB) :
    StoreBE.ARM64.SamePublic v w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a.output, b.output, sequenceLoan, sequenceLoan, same.slotLoan]
  · rw [a.output, b.output]
  · rw [a.sp, b.sp, same.stack]
  · rw [a.link, b.link, same.instructionBase]

end Discv5.ChallengeNew.ARM64
