import Proofs.Discv5OnAddNodeSnapshot
import Proofs.Discv5OnAddNodeARM64Return
import Proofs.Discv5OnAddNodeARM64Node

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64
open Discv5.NodeAdd.ARM64 (node_id_at view stateBase)

def reader (s : State) : Reader :=
  let m := s.mem
  ⟨m.read8,m.read64,LogDistance.ARM64.readNodeId m,
    fun a => by simpa only [BitVec.add_zero,show BitVec.ofNat 64 0 = 0#64 from rfl] using load64 m a 0,
    fun a _ fit => node_id_at m a fit⟩

theorem snapshot {l : Layout} {s t : State} (v : l.Valid)
    (before : s.readReg64 .x0 = l.workspace.base)
    (after : t.readReg64 .x0 = l.workspace.base)
    (ptr : stateBase s = l.state)
    (eq : ∀ a, l.context.Contains a ∨ l.stateRegion.Contains a →
      t.mem.read8 a = s.mem.read8 a) :
    stateBase t = l.state ∧ TableSame (view t) (view s) := by
  change (reader s).word ((s.readReg64 .x0) + 8#64) = _ at ptr
  change (reader t).word ((t.readReg64 .x0) + 8#64) = _ ∧
    TableSame ((reader t).table (t.readReg64 .x0)) ((reader s).table (s.readReg64 .x0))
  rw [before] at ptr
  rw [before,after]
  exact Reader.preserved (m := reader t) (n := reader s) v eq ptr

end Discv5.OnAddNode.ARM64
