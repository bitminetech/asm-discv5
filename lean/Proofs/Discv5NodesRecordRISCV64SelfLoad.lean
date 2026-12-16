import Proofs.Discv5NodesRecordRISCV64Outer
import Proofs.Discv5NodesRecordRISCV64SelfLoan

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D Discv5.Baseline
open Discv5.Requirements.ByteEqual.RISCV64
open Discv5.Model.ByteEqual.RISCV64 (left right remaining link pc entryAlignment ReplayEnvironment Preserves)
open Discv5.LogDistance.RISCV64 (Machine readNodeId)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (Kept)
open Discv5.OnAddNode (Published)
open Discv5.OnAddNode.RISCV64 (atBase)

structure SelfMap (l : Layout) (p : Placement) (s : Machine) (addr : Discv5.Baseline.Address) (resumePC : Discv5.Baseline.Address) : Prop where
  ram : ReplayEnvironment (view p s) s (addr) l.selfId ⟨l.output.base,32⟩
  aligned : (addr).toNat % entryAlignment = 0
  even : Sail.BitVec.access resumePC 0 = 0#1
  exec : (view p s).executable resumePC
  outside : ∀ i ∈ Model.ByteEqual.RISCV64.sites, resumePC ≠ addr + BitVec.ofNat 64 i.offset

structure SelfLoad (l : Layout) (p : Placement) (initial : Machine) (base : Discv5.Baseline.Address) : Prop where
  mapped : ∀ s : Machine, Live p initial s →
    Outer l p initial s →
    SelfMap l p s (NodesRecord.RISCV64.childPC base .equal) (sitePC base 95)

theorem equal_access {l : Layout} {p : Placement} {base : Discv5.Baseline.Address}
    {initial s : Machine} (v : l.Valid) (h : HeaderEntry l p initial base)
    (load : SelfLoad l p initial base) (keep : Retained l p base initial s)
    (live : Live p initial s)
    (here : s.regs.get? .PC = some (NodesRecord.RISCV64.childPC base .equal))
    (lr : s.regs.get? .x1 = some (sitePC base 95))
    (sp : s.regs.get? .x2 = some l.childSP)
    (a : s.regs.get? .x10 = some l.selfId.base)
    (b : s.regs.get? .x11 = some l.output.base)
    (size : s.regs.get? .x12 = some 32#64) :
    Requirements.ByteEqual.RISCV64.Entry (view p s) s := by
  have codeMap := load.mapped s live (keep.external h)
  have atChild : pc s = NodesRecord.RISCV64.childPC base .equal := by simp [pc,here]
  have back : link s = sitePC base 95 := by simp [link,lr]
  exact equal_entry v h.target sp a
    b size (by rw [atChild]; exact codeMap.ram) (by rw [atChild]; exact codeMap.aligned)
    (by rw [atChild]; exact here) (by rw [back]; exact lr) (by rw [back]; exact codeMap.even) (by rw [back]; exact codeMap.exec)
    (by rw [atChild,back]; exact codeMap.outside)

end Discv5.NodesRecord.RISCV64
