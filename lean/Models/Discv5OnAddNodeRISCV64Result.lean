import Models.Discv5NodeAddRISCV64Contract

noncomputable section

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline Discv5.NodeAdd
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Access Placement view savedGpr)
open Discv5.NodeAdd.RISCV64

/-- The native routing changes and untouched bytes for a decision supplied
by the event reference. No decoder scratch or return-register value is
used to select which branch must be proved. -/
def NodeResult (p : Placement) (s t : Machine) (enr : EthLib.Networking.Enr.Enr)
    (decision : NodeAdd.Decision) : Prop :=
    let table := tableView p s
    let record := decodedRecord p s enr
    t.regs.get? .x10 = some (decisionPointer p s decision) ∧
    (∀ i marker bucket ep, decision = .install i marker bucket ep →
      (∀ j < 448, slotByte p t (slotAddress table i) j = installSlot table record marker bucket ep j) ∧
      mappedBytes (view p t) (stateBase p s + 168#64) 8 = refreshTime table ∧
      (∀ physical, ¬RegionOwns p (stack s) physical → ¬SlotOwns p s i physical →
        ¬RegionOwns p (refreshLoan p s) physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?)) ∧
    (∀ i ep, decision = .refresh i ep →
      (∀ j < 448, slotByte p t (slotAddress table i) j =
        setPayload record ep (slotByte p s (slotAddress table i)) j) ∧
      mappedBytes (view p t) (stateBase p s + 168#64) 8 = nextRefresh p s ∧
      (∀ physical, ¬RegionOwns p (stack s) physical → ¬SlotOwns p s i physical →
        t.mem[physical.toNat]? = s.mem[physical.toNat]?)) ∧
    ((decision = .omit ∨ ∃ i, decision = .retain i) →
      ∀ physical, ¬RegionOwns p (stack s) physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?)

end Discv5.OnAddNode.RISCV64
