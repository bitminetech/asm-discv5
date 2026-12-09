import Proofs.Discv5WakeupRISCV64ContractReference

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def Protected (p : Placement) (s : Machine) (base a : Address) : Prop :=
  (callerCode base).Contains a ∨ CanRead p s a ∨ CanWrite p s a ∨
  Discv5.Action.RISCV64.TextLoan (target base) a ∨
  (Discv5.Action.RISCV64.scratchLoan s).Contains a ∨ (nestedStack s).Contains a

def WrapperFootprint (p : Placement) (trace : Transcript) (phys : Address) : Prop :=
  ∃ e, (e ∈ trace.before ∨ e ∈ trace.after) ∧
    ((∃ g ∈ e.granules, ∃ i < g.2, phys = p.physical (g.1 + BitVec.ofNat 64 i)) ∨
     ∃ a n, (e.read = some (a,n) ∨ e.write = some (a,n)) ∧
       ∃ i < n, phys = p.physical (a + BitVec.ofNat 64 i))

def Footprint (p : Placement) (trace : Transcript) (phys : Address) : Prop :=
  WrapperFootprint p trace phys ∨ Discv5.Action.RISCV64.PhysicalFootprint p trace.action phys

def PeerWrites (p : Placement) (s : Machine) (base : Address) (writes : List Address) : Prop :=
  ∀ phys ∈ writes, ¬ ∃ a, Protected p s base a ∧ p.physical a = phys

theorem action_protected {p : Placement} {s before : Machine} {base a : Address}
    (inputs : CallInputs p s before base)
    (owned : Discv5.Action.RISCV64.Protected p (target base) before a) : Protected p s base a := by
  rcases owned with text | read
  · exact .inr (.inr (.inr (.inl text)))
  · rcases read with scratchRead | write
    · exact .inr (.inr (.inr (.inr (.inl (by
        simpa only [Discv5.Action.RISCV64.scratchLoan, inputs.scratchField] using scratchRead)))))
    · rcases write with stackWrite | bufferWrite
      · have same : Discv5.Bucket.RISCV64.stack before = nestedStack s := by
          unfold Discv5.Bucket.RISCV64.stack nestedStack
          rw [inputs.sp]
        exact .inr (.inr (.inr (.inr (.inr (same ▸ stackWrite)))))
      · have same : Discv5.Action.RISCV64.bufferLoan p before = outputLoan p s := by
          simp only [Discv5.Action.RISCV64.bufferLoan, outputLoan, inputs.buffer, inputs.capacity]
        exact .inr (.inr (.inl (.inr (same ▸ bufferWrite))))

/-- Every physical byte touched by the wrapper, Action or Zero lies in the
protected loans; disjoint peer writes therefore cannot interfere. -/
theorem concurrency {p : Placement} {actual : Nat} {s final : Machine} {base : Address} {trace : Transcript}
    (entry : FrameEntry p s base) (data : CallEntryData p actual s base)
    (completed : Completed base s final trace) :
    (∀ phys, Footprint p trace phys → ∃ a, Protected p s base a ∧ p.physical a = phys) ∧
    ∀ writes, PeerWrites p s base writes → ∀ phys, Footprint p trace phys → phys ∉ writes := by
  have safe := memory_safety entry data completed
  have contained (phys : Address) (seen : Footprint p trace phys) :
      ∃ a, Protected p s base a ∧ p.physical a = phys := by
    rcases seen with ⟨e, body, fetch | dataHit⟩ | actionHit
    · have grant := body.elim (fun h => safe.1 e h) (fun h => safe.2.1 e h)
      obtain ⟨g, found, i, hi, eq⟩ := fetch
      have own := (grant.1 g found i hi).1
      exact ⟨_, .inl own, eq.symm⟩
    · have grant := body.elim (fun h => safe.1 e h) (fun h => safe.2.1 e h)
      obtain ⟨a, n, hit, i, hi, eq⟩ := dataHit
      rcases hit with read | write
      · have own := (grant.2.1 a n read i hi).1
        exact ⟨_, .inr (.inl own), eq.symm⟩
      · have own := (grant.2.2 a n write i hi).1
        exact ⟨_, .inr (.inr (.inl own)), eq.symm⟩
    · obtain ⟨extent, before, after, callee, inputs, action, _, _⟩ := safe.2.2.1
      have contract := RISCV64.discv5_action.equal
      obtain ⟨a, owned, eq⟩ := contract.concurrency.1 p extent before (target base) after trace.action callee action phys actionHit
      exact ⟨a, action_protected inputs owned, eq⟩
  exact ⟨contained, fun writes peer phys seen member => peer phys member (contained phys seen)⟩

end Discv5.Wakeup.RISCV64
