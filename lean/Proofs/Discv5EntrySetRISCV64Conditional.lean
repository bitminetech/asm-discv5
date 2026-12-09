import Proofs.Discv5EntrySetRISCV64AllGranted
import Proofs.Discv5EntrySetRISCV64FailureWrite
import Proofs.Discv5EntrySetRISCV64Public

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

/-- Consequences of the remaining whole-trace noninterference obligation. -/
def PublicTraceClaim : Prop :=
  ∀ p q s t base u v a b, Entry p s base → Entry q t base → SamePublic p q s t →
    Completed base s u a → Completed base t v b → a = b

theorem concurrency_from_public (checked : Equal Discv5.Copy.RISCV64.requirements)
    (publicTrace : PublicTraceClaim) :
    ∀ p q s t base u trace, Entry p s base → Entry q t base → SamePublic p q s t →
      Agreement p q s t base → Completed base s u trace →
      ∃ v, Completed base t v trace ∧ Result q t v ∧ OutsideWrites q t v := by
  intro p q s t base u trace left right pub agreement done
  obtain ⟨v,other,otherDone,_,_,_,_,_⟩ := termination right checked
  have same := publicTrace p q s t base u v trace other left right pub done otherDone
  subst other
  exact ⟨v,otherDone,reference_result right checked otherDone,(abi_effects right checked otherDone).2.2.2⟩

theorem disclosure_from_public (checked : Equal Discv5.Copy.RISCV64.requirements)
    (publicTrace : PublicTraceClaim) :
    ∀ p q s t base u v a b, Entry p s base → Entry q t base → SamePublic p q s t →
      Completed base s u a → Completed base t v b → a = b ∧ u.regs.get? .x10 = v.regs.get? .x10 := by
  intro p q s t base u v a b left right pub runA runB
  exact ⟨publicTrace p q s t base u v a b left right pub runA runB,
    public_return left right checked pub runA runB⟩

theorem timing_from_public (publicTrace : PublicTraceClaim) :
    ∀ latency p q s t base u v a b, Entry p s base → Entry q t base → SamePublic p q s t →
      Completed base s u a → Completed base t v b → cost latency a = cost latency b := by
  intro latency p q s t base u v a b left right pub runA runB
  rw [publicTrace p q s t base u v a b left right pub runA runB]


theorem equal_from_public (checked : Equal Discv5.Copy.RISCV64.requirements)
    (publicTrace : PublicTraceClaim) : Equal requirements := by
  refine ⟨?_,?_,?_,?_,?_,publicTrace,disclosure_from_public checked publicTrace,
    timing_from_public publicTrace,?_⟩
  · constructor
    · intro p s base t trace entry done
      exact reference_result entry checked done
    · intro p s base t trace entry done failed
      exact failure_writes entry checked done failed
  · intro p s base t trace entry done
    exact (abi_effects entry checked done).1
  · intro p s base t trace entry done
    exact memory_safety entry checked done
  · intro p s base entry
    exact termination entry checked
  · constructor
    · intro p s base t trace entry done phys foot
      exact concurrency_footprint entry checked done phys foot
    · exact concurrency_from_public checked publicTrace
  · intro p s base t trace entry done
    exact ⟨(abi_effects entry checked done).2.1,(abi_effects entry checked done).2.2.2⟩

end Discv5.EntrySet.RISCV64
