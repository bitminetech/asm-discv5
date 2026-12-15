import Models.Discv5NodeAddX86_64Contract

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline Discv5.NodeAdd
open X86
open Discv5.NodeAdd.X86_64

/-- The native routing changes and untouched bytes for a decision supplied
by the event reference. No decoder scratch or return-register value is
used to select which branch must be proved. -/
def NodeResult (s t : Cpu) (enr : EthLib.Networking.Enr.Enr)
    (decision : NodeAdd.Decision) : Prop :=
    t.regs.rax = decisionPointer s decision ∧
    (∀ i marker bucket ep, decision = .install i marker bucket ep →
      t.regs.rax = slotAddress (view s) i ∧
      (∀ j < 448, t.mem.read (slotAddress (view s) i + BitVec.ofNat 64 j) =
        installedByte s enr (endpointByte ep) marker bucket j) ∧
      t.mem.readSize .q (stateBase s+168#64) = (if nextRefresh s = 0#64 then now s + 1000#64 else nextRefresh s)) ∧
    (∀ i ep, decision = .refresh i ep →
      t.regs.rax = slotAddress (view s) i ∧
      (∀ j < 448, t.mem.read (slotAddress (view s) i + BitVec.ofNat 64 j) =
        refreshedByte s enr ep (slotAddress (view s) i) j) ∧
      t.mem.readSize .q (stateBase s+168#64) = nextRefresh s) ∧
    ((decision = .omit ∨
      ∃ i, decision = .retain i) →
      ∀ p, ¬(stack s).Contains p → t.mem.read p = s.mem.read p) ∧
    (∀ p, ¬(stack s).Contains p → ¬(⟨t.regs.rax,448⟩ : Region).Contains p →
      ¬(refreshLoan s).Contains p → t.mem.read p = s.mem.read p)

end Discv5.OnAddNode.X86_64
