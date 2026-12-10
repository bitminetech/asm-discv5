import Models.Discv5NodeAddARM64Contract

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ s u enr, Entry s enr →
    StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u → u.pc = continuation s →
    u.readReg64 .x0 = resultFor s (reference (view s) (decodedRecord s enr)) ∧
    (∀ i marker bucket ep, reference (view s) (decodedRecord s enr) = .install i marker bucket ep →
      u.readReg64 .x0 = slotAddress (view s) i ∧ NativePayloadProvenance s enr u.mem i ∧
      Discv5.ENREndpoint.ARM64.readEndpoint u.mem (slotAddress (view s) i+72#64) = ep ∧
      Discv5.Copy.ARM64.readBytes u.mem (slotAddress (view s) i+104#64) 2 = [marker,bucket] ∧
      u.mem.read64 (slotAddress (view s) i+112#64) = BitVec.ofNat 64 enr.seq.toNat ∧
      u.mem.read64 (slotAddress (view s) i+120#64) = now s ∧
      u.mem.read64 (slotAddress (view s) i+128#64) = now s ∧
      u.mem.read64 (slotAddress (view s) i+136#64) = BitVec.ofNat 64 (recordLength s) ∧
      ∀ n, ((65≤n ∧ n<72) ∨ (106≤n ∧ n<112) ∨ (144+recordLength s≤n ∧ n<448)) →
        u.mem.read8 (slotAddress (view s) i+BitVec.ofNat 64 n) = 0) ∧
    (∀ i ep, reference (view s) (decodedRecord s enr) = .refresh i ep →
      u.readReg64 .x0 = slotAddress (view s) i ∧ NativePayloadProvenance s enr u.mem i ∧
      Discv5.ENREndpoint.ARM64.readEndpoint u.mem (slotAddress (view s) i+72#64) = ep ∧
      u.mem.read64 (slotAddress (view s) i+112#64) = BitVec.ofNat 64 enr.seq.toNat ∧
      u.mem.read64 (slotAddress (view s) i+136#64) = BitVec.ofNat 64 (recordLength s) ∧
      ∀ off len, ((65≤off ∧ off+len≤72) ∨ (104≤off ∧ off+len≤112) ∨
        (120≤off ∧ off+len≤136) ∨ (144+recordLength s≤off ∧ off+len≤448)) →
        Discv5.Copy.ARM64.readBytes u.mem (slotAddress (view s) i+BitVec.ofNat 64 off) len =
        Discv5.Copy.ARM64.readBytes s.mem (slotAddress (view s) i+BitVec.ofNat 64 off) len) ∧
    (∀ i marker bucket ep, reference (view s) (decodedRecord s enr) = .install i marker bucket ep →
      u.mem.read64 (stateBase s+168#64) =
        (if (view s).nextRefresh = 0#64 then now s+1000#64 else (view s).nextRefresh) ∧
      ∀ a, (tableLoan s).Contains a → ¬(⟨slotAddress (view s) i,448⟩ : Region).Contains a →
        u.mem.cells a = s.mem.cells a) ∧
    (∀ i ep, reference (view s) (decodedRecord s enr) = .refresh i ep →
      u.mem.read64 (stateBase s+168#64) = (view s).nextRefresh ∧
      ∀ a, (tableLoan s).Contains a → ¬(⟨slotAddress (view s) i,448⟩ : Region).Contains a →
        u.mem.cells a = s.mem.cells a) ∧
    ((reference (view s) (decodedRecord s enr) = .omit ∨
      ∃ i, reference (view s) (decodedRecord s enr) = .retain i) →
      (∀ a, (stateHeader s).Contains a → u.mem.cells a = s.mem.cells a) ∧
      (∀ a, (tableLoan s).Contains a → u.mem.cells a = s.mem.cells a) ∧
      ∀ a, u.mem.perm a = s.mem.perm a)
  abi := ∀ s u enr, Entry s enr →
    StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u → u.pc = continuation s →
    u.sp = s.sp ∧ Discv5.NodeFind.ARM64.keptMachine u = Discv5.NodeFind.ARM64.keptMachine s ∧
    u.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
    ∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → u.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  memorySafety := ∀ s u enr n, Entry s enr →
    RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u →
    (stack s).base.toNat ≤ u.sp.toNat ∧ u.sp.toNat ≤ s.sp.toNat ∧
    (u.pc ≠ continuation s → ∃ i, (program s.pc).fetchMem u.mem u.pc = some i ∧
      DataLoaned s (.caller (observe u i)) ∧ Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true ∧
      (∀ a width, (observe u i).read = some (a,width) → u.mem.canRead a width = true) ∧
      (∀ a width, (observe u i).write = some (a,width) → u.mem.canWrite a width = true) ∧
      u.pc.toNat % 4 = 0 ∧ u.mem.canExec u.pc 4 = true ∧
      ∃ r, r ∈ codeRegions s ∧ ∀ j<4, r.Contains (u.pc+BitVec.ofNat 64 j))
  termination := ∀ s enr, Entry s enr → ∃ t n,
    RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s t ∧
    t.pc = continuation s ∧ n ≤ 215171 ∧
    ∀ k u, RetiresUntil (program s.pc) (fun st => st.pc = continuation s) k s u →
      ∃ remaining, k + remaining ≤ 215171 ∧
        RetiresUntil (program s.pc) (fun st => st.pc = continuation s) remaining u t
  concurrency := ∀ s t u enr events n, Entry s enr → Completed s t events →
    RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u →
    ∀ peer byte, (∀ r ∈ codeRegions s, ¬r.Contains peer) →
      (∀ r ∈ readRegions s, ¬r.Contains peer) → (∀ r ∈ writeRegions s, ¬r.Contains peer) →
      SupportedRetires s.pc (continuation s) (patch u peer byte)
        ((events.map eventAccess).drop n) (patch t peer byte)
  publicTrace := ∀ a b left right ua ub n, Entry a left → Entry b right → PublicEq a b left right →
    RetiresUntil (program a.pc) (fun st => st.pc = continuation a) n a ua →
    RetiresUntil (program b.pc) (fun st => st.pc = continuation b) n b ub →
    ∃ trace, AccessRetires a.pc (continuation a) a trace ua ∧ AccessRetires b.pc (continuation b) b trace ub
  disclosure := ∀ a b left right ta tb ea eb, Entry a left → Entry b right → PublicEq a b left right →
    Completed a ta ea → Completed b tb eb → ta.readReg64 .x0 = tb.readReg64 .x0
  timing := ∀ (latency : Access → Nat) a b left right ta tb ea eb, Entry a left → Entry b right → PublicEq a b left right →
    Completed a ta ea → Completed b tb eb →
    ((ea.map eventAccess).map latency).sum = ((eb.map eventAccess).map latency).sum
  effects := (∀ i ∈ (instructions ++ Discv5.ENREndpoint.ARM64.instructions ++
      Discv5.Model.ByteEqual.ARM64.instructions ++ Discv5.NodeFind.ARM64.instructions ++
      Discv5.IPFits.ARM64.instructions ++ Discv5.Bucket.ARM64.instructions ++
      Discv5.Model.NodeCount.ARM64.instructions ++ Discv5.Zero.ARM64.instructions ++
      Discv5.Copy.ARM64.instructions ++ Discv5.LogDistance.ARM64.instructions ++
      Discv5.IPLAN.ARM64.instructions ++ Discv5.Model.PrefixEqual.ARM64.instructions),
      Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true) ∧
    (∀ s u enr, Entry s enr → StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u →
      u.pc = continuation s → (∀ a, ¬(stack s).Contains a → ¬(tableLoan s).Contains a →
        ¬(refreshLoan s).Contains a → u.mem.cells a = s.mem.cells a) ∧ ∀ a, u.mem.perm a = s.mem.perm a)

end Discv5.NodeAdd.ARM64
