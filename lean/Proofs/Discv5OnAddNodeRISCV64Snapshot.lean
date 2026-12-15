import Proofs.Discv5OnAddNodeSnapshot
import Proofs.Discv5OnAddNodeRISCV64Return
import Proofs.Discv5OnAddNodeRISCV64Node

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (node_id_byte tableView stateBase)

def reader (p : Placement) (s : Machine) : Reader :=
  let m := (view p s)
  ⟨m.byteAt,fun a => mappedBytes m a 8,LogDistance.RISCV64.readNodeId m,
    fun a => by simpa only [BitVec.add_zero,show BitVec.ofNat 64 0 = 0#64 from rfl] using load64 m a 0,
    fun a _ fit => node_id_byte m a fit⟩

theorem snapshot (p : Placement) {l : Layout} {s t : Machine} (v : l.Valid)
    (before : (s.regs.get? .x10).getD 0 = l.workspace.base)
    (after : (t.regs.get? .x10).getD 0 = l.workspace.base)
    (ptr : stateBase p s = l.state)
    (eq : ∀ a, l.context.Contains a ∨ l.stateRegion.Contains a →
      (view p t).byteAt a = (view p s).byteAt a) :
    stateBase p t = l.state ∧ TableSame (tableView p t) (tableView p s) := by
  change (reader p s).word (((s.regs.get? .x10).getD 0) + 8#64) = _ at ptr
  change (reader p t).word (((t.regs.get? .x10).getD 0) + 8#64) = _ ∧
    TableSame ((reader p t).table ((t.regs.get? .x10).getD 0)) ((reader p s).table ((s.regs.get? .x10).getD 0))
  rw [before] at ptr
  rw [before,after]
  exact Reader.preserved (m := reader p t) (n := reader p s) v eq ptr

end Discv5.OnAddNode.RISCV64
