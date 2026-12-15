import ImportedProofs.Discv5OnAddNode.RISCV64DecoderRegs

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {t : Machine}
    {e : Entry l p base s linked} {f : Entry l p base t linked}
    {ba bb : List Copy.RISCV64.Access} {ea eb : Trace} {u w : Machine}

/-- A common first-return trace for the two actual Sail inputs. Both
    executions also carry the complete result and resource bound. -/
theorem decoder_trace (a : Front e ba ea u) (b : Front f bb eb w)
    (regs : ∀ r, s.regs.get? r = t.regs.get? r) :
    ∃ tr : Trace, ∃ left right x y, tr.steps ≤ decoderBound linked ∧
      a.lane.Scheduled 0 tr left x ∧ Finished a.lane left x ∧
      b.lane.Scheduled 0 tr right y ∧ Finished b.lane right y := by
  obtain ⟨ha⟩ := a.decodeEntry
  obtain ⟨hb⟩ := b.decodeEntry
  obtain ⟨tr,bound,⟨left,x,path,done⟩,⟨right,y,path',done'⟩⟩ :=
    ENRDecode.RISCV64.Both.complete ha.toLoader hb.toLoader (decoder_regs a b regs) 0 0
  exact ⟨tr,left,right,x,y,bound,done.scheduled ha path,done,done'.scheduled hb path',done'⟩

end Discv5.OnAddNode.RISCV64
