import Proofs.Discv5OnAddNodeSnapshot
import Proofs.Discv5OnAddNodeX86_64Return
import Proofs.Discv5OnAddNodeX86_64Node

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (node_id_at view stateBase)

def reader (s : Cpu) : Reader :=
  let m := s.mem
  ⟨m.read,m.readSize .q,LogDistance.X86_64.readNodeId m,
    fun a => by simpa only [BitVec.add_zero,show BitVec.ofNat 64 0 = 0#64 from rfl] using load64 m a 0,
    fun a _ fit => node_id_at m a fit⟩

theorem snapshot {l : Layout} {s t : Cpu} (v : l.Valid)
    (before : s.regs.rdi = l.workspace.base)
    (after : t.regs.rdi = l.workspace.base)
    (ptr : stateBase s = l.state)
    (eq : ∀ a, l.context.Contains a ∨ l.stateRegion.Contains a →
      t.mem.read a = s.mem.read a) :
    stateBase t = l.state ∧ TableSame (view t) (view s) := by
  change (reader s).word ((s.regs.rdi) + 8#64) = _ at ptr
  change (reader t).word ((t.regs.rdi) + 8#64) = _ ∧
    TableSame ((reader t).table (t.regs.rdi)) ((reader s).table (s.regs.rdi))
  rw [before] at ptr
  rw [before,after]
  exact Reader.preserved (m := reader t) (n := reader s) v eq ptr

end Discv5.OnAddNode.X86_64
