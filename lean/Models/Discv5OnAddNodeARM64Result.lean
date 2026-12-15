import Models.Discv5NodeAddARM64Contract

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline Discv5.NodeAdd
open Arm64
open Discv5.NodeAdd.ARM64

/-- The native routing changes and untouched bytes for a decision supplied
by the event reference. No decoder scratch or return-register value is
used to select which branch must be proved. -/
def NodeResult (s t : State) (enr : EthLib.Networking.Enr.Enr)
    (decision : NodeAdd.Decision) : Prop :=
    t.readReg64 .x0 = resultFor s decision ∧
    (∀ i marker bucket ep, decision = .install i marker bucket ep →
      t.readReg64 .x0 = slotAddress (view s) i ∧ NativePayloadProvenance s enr t.mem i ∧
      Discv5.ENREndpoint.ARM64.readEndpoint t.mem (slotAddress (view s) i+72#64) = ep ∧
      Discv5.Copy.ARM64.readBytes t.mem (slotAddress (view s) i+104#64) 2 = [marker,bucket] ∧
      t.mem.read64 (slotAddress (view s) i+112#64) = BitVec.ofNat 64 enr.seq.toNat ∧
      t.mem.read64 (slotAddress (view s) i+120#64) = now s ∧
      t.mem.read64 (slotAddress (view s) i+128#64) = now s ∧
      t.mem.read64 (slotAddress (view s) i+136#64) = BitVec.ofNat 64 (recordLength s) ∧
      ∀ n, ((65≤n ∧ n<72) ∨ (106≤n ∧ n<112) ∨ (144+recordLength s≤n ∧ n<448)) →
        t.mem.read8 (slotAddress (view s) i+BitVec.ofNat 64 n) = 0) ∧
    (∀ i ep, decision = .refresh i ep →
      t.readReg64 .x0 = slotAddress (view s) i ∧ NativePayloadProvenance s enr t.mem i ∧
      Discv5.ENREndpoint.ARM64.readEndpoint t.mem (slotAddress (view s) i+72#64) = ep ∧
      t.mem.read64 (slotAddress (view s) i+112#64) = BitVec.ofNat 64 enr.seq.toNat ∧
      t.mem.read64 (slotAddress (view s) i+136#64) = BitVec.ofNat 64 (recordLength s) ∧
      ∀ off len, ((65≤off ∧ off+len≤72) ∨ (104≤off ∧ off+len≤112) ∨
        (120≤off ∧ off+len≤136) ∨ (144+recordLength s≤off ∧ off+len≤448)) →
        Discv5.Copy.ARM64.readBytes t.mem (slotAddress (view s) i+BitVec.ofNat 64 off) len =
        Discv5.Copy.ARM64.readBytes s.mem (slotAddress (view s) i+BitVec.ofNat 64 off) len) ∧
    (∀ i marker bucket ep, decision = .install i marker bucket ep →
      t.mem.read64 (stateBase s+168#64) =
        (if (view s).nextRefresh = 0#64 then now s+1000#64 else (view s).nextRefresh) ∧
      ∀ a, (tableLoan s).Contains a → ¬(⟨slotAddress (view s) i,448⟩ : Region).Contains a →
        t.mem.cells a = s.mem.cells a) ∧
    (∀ i ep, decision = .refresh i ep →
      t.mem.read64 (stateBase s+168#64) = (view s).nextRefresh ∧
      ∀ a, (tableLoan s).Contains a → ¬(⟨slotAddress (view s) i,448⟩ : Region).Contains a →
        t.mem.cells a = s.mem.cells a) ∧
    ((decision = .omit ∨
      ∃ i, decision = .retain i) →
      (∀ a, (stateHeader s).Contains a → t.mem.cells a = s.mem.cells a) ∧
      (∀ a, (tableLoan s).Contains a → t.mem.cells a = s.mem.cells a) ∧
      ∀ a, t.mem.perm a = s.mem.perm a)

end Discv5.OnAddNode.ARM64
