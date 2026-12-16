import Proofs.Discv5NodesRecordRISCV64EmitKeep
import Proofs.Discv5NodesRecordActionSpace
import Proofs.Discv5NodesRecordRISCV64Emit

namespace Discv5.NodesRecord.EmitRISCV64
open Discv5.Baseline
open Discv5.EmitFound.RISCV64
open Discv5.NodesRecord.RISCV64 (Retained)
open Discv5.OnAddNode.RISCV64 (reader)
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

variable {l : Layout} {p : Placement} {base : Address} {s u t : Machine} {r : ENRDecode.CheckedRecord}

theorem frame (v : l.Valid) (target : l.target = .riscv64)
    (sp : u.regs.get? .x2 = some l.childSP)
    (bufferAt : Action.RISCV64.buffer p u = l.actions.base)
    (capacity : Action.RISCV64.capacity p u = l.actions.size)
    (cache : Cache p u r.record) (result : EmitFound.RISCV64.Result p u t r.record)
    (keep : Retained l p base s u)
    (apart : ∀ a b, l.workspace.Contains a ∨ l.stateRegion.Contains a →
      l.childStack.Contains b ∨ l.actions.Contains b → p.physical a ≠ p.physical b) :
    Retained l p base s t ∧ InputsSame l (reader p t) (reader p u) := by
  have outside := emit_cells (r := r) v target sp bufferAt capacity cache result
  refine ⟨⟨fun a out => (outside a ?_).trans (keep.cells a out)⟩,?_⟩
  · intro b hit eq
    exact hit.elim (out b eq.symm).decoder (out b eq.symm).actions
  · intro a hit
    apply congrArg (fun o : Option (BitVec 8) => o.getD 0) (outside (p.physical a) _)
    exact fun b change eq => apart a b hit change eq.symm

end Discv5.NodesRecord.EmitRISCV64
