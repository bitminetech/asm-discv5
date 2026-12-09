import Proofs.Discv5WakeupRISCV64Disclosure

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access view savedGpr)

/-- Caller, Linux RAM, exact code and nested-call loan assumptions. -/
def Entry (p : Placement) (actual : Nat) (s : Machine) (base : Address) : Prop :=
  FrameEntry p s base ∧ CallEntryData p actual s base

def Agreement (p q : Placement) (s t : Machine) (base : Address) : Prop :=
  ∀ a, Protected p s base a → (view p s).byteAt a = (view q t).byteAt a

/-- Deadlines are secret; refresh presence, activity, addresses and buffer
occupancy are public. Costs price public wrapper and nested-action events. -/
def requirements : Requirements where
  image := image
  reference := ∀ p actual s base final trace, Entry p actual s base → Completed base s final trace → Result p s final
  abi := ∀ p actual s base final trace, Entry p actual s base → Completed base s final trace →
    final.regs.get? .PC = some (link s) ∧ final.regs.get? .x2 = s.regs.get? .x2 ∧
    ∀ i < 13, savedGpr final i = savedGpr s i
  memorySafety := ∀ p actual s base final trace, Entry p actual s base → Completed base s final trace →
    Safe p s final base trace ∧ ∀ phys, ¬ PrivatePhysical p s phys → ¬ PublishedPhysical p s phys →
      final.mem[phys.toNat]? = s.mem[phys.toNat]?
  termination := ∀ p actual s base, Entry p actual s base → ∃ final trace, Completed base s final trace ∧
    trace.length ≤ 554 ∧ FirstReturn s trace ∧ ∀ u other, Completed base s u other → u = final ∧ other = trace
  concurrency :=
    (∀ p actual s base final trace, Entry p actual s base → Completed base s final trace →
      (∀ phys, Footprint p trace phys → ∃ a, Protected p s base a ∧ p.physical a = phys) ∧
      ∀ writes, PeerWrites p s base writes → ∀ phys, Footprint p trace phys → phys ∉ writes) ∧
    ∀ p q e f s u base final trace, Entry p e s base → Entry q f u base → SamePublic p q s u →
      Agreement p q s u base → Completed base s final trace →
      ∃ v, Completed base u v trace ∧ Result q u v
  publicTrace := ∀ p q e f s u base t v trace other, Entry p e s base → Entry q f u base → SamePublic p q s u →
    Completed base s t trace → Completed base u v other → trace = other
  disclosure := ∀ p q e f s u base t v trace other, Entry p e s base → Entry q f u base → SamePublic p q s u →
    expected p s = expected q u → Completed base s t trace → Completed base u v other →
    trace = other ∧ recordObservation p s t = recordObservation q u v
  timing := ∀ wrapper action p q e f s u base t v trace other, Entry p e s base → Entry q f u base → SamePublic p q s u →
    Completed base s t trace → Completed base u v other → Cost wrapper action trace = Cost wrapper action other
  effects := ∀ p actual s base final trace, Entry p actual s base → Completed base s final trace →
    final.tags = s.tags ∧ final.sailOutput = s.sailOutput ∧ final.cycleCount = s.cycleCount ∧ final.choiceState = s.choiceState

end Discv5.Wakeup.RISCV64
