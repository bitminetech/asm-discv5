import ImportedProofs.Secp256k1PointAffine.ARM64.PublicSuffix

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow)

theorem WrapperPublic.scheduled_trace {s t : Arm64.State} (same : WrapperPublic s t)
    (hs : WrapperEntry s) (ht : WrapperEntry t) {left right : BorrowScope}
    (ls : ChildBorrow left (executionScope s)) (lt : ChildBorrow right (executionScope t))
    (es : BorrowEnvironment left (fun _ => True)) (et : BorrowEnvironment right (fun _ => True))
    (i j : Nat) :
    ∃ (events : List InstructionObservation) (u v : Arm64.State),
      ScheduledResult s es i events u ∧ ScheduledResult t et j events v := by
  obtain ⟨a⟩ := hs.view.functionalStages
  obtain ⟨b⟩ := ht.view.functionalStages
  have viewed : WrapperPublic (wrapperView s) (wrapperView t) :=
    ⟨same.pc, same.sp, same.out, same.input, same.link⟩
  have events := viewed.full_trace hs.view ht.view a b
  obtain ⟨u, outputS⟩ := hs.scheduledStages ls es i a
  obtain ⟨v, outputT⟩ := ht.scheduledStages lt et j b
  exact ⟨_, u, v, outputS, events.symm ▸ outputT⟩

/-- Imported ARM64 wrapper equality. The caller supplies the linked routine images and concrete
buffer grants. The peer may advance independently at every instruction within the parent's borrow.
The public trace depends on placement, stack, argument pointers and return address. -/
structure Equal : Prop where
  functional : ∀ {s : Arm64.State}, WrapperEntry s → ∀ {parent : BorrowScope},
    ChildBorrow parent (executionScope s) →
    ∀ (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat),
      ∃ (events : List InstructionObservation) (done : Arm64.State), ScheduledResult s env tick events done
  publicTrace : ∀ {s t : Arm64.State}, WrapperPublic s t → WrapperEntry s → WrapperEntry t →
    ∀ {left right : BorrowScope},
      ChildBorrow left (executionScope s) → ChildBorrow right (executionScope t) →
      ∀ (es : BorrowEnvironment left (fun _ => True)) (et : BorrowEnvironment right (fun _ => True))
        (i j : Nat), ∃ (events : List InstructionObservation) (u v : Arm64.State),
          ScheduledResult s es i events u ∧ ScheduledResult t et j events v

theorem equal : Equal :=
  ⟨WrapperEntry.scheduledReplay, WrapperPublic.scheduled_trace⟩

end Discv5.Imported.Secp256k1PointAffine.ARM64
