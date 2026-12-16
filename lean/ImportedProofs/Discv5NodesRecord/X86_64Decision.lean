import ImportedProofs.Discv5NodesRecord.X86_64Buffers
import ImportedProofs.Discv5OnAddNode.Decision

namespace Discv5.NodesRecord.X86_64
open Discv5.OnAddNode (RecordAt extent apart opposite word_at window_base Target observeBytes observe_succ word64)
open Discv5.OnAddNode (Decoded decoder_decision)
open Discv5.OnAddNode.X86_64 (atBase)
open Discv5.OnAddNode.X86_64 (load64)
open X86 Discv5.Baseline
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation outcomeStatus octets_at)

theorem decoder_result {l : Layout} {desc : Descriptor l} {s last : Cpu} {mode : LinkLayout}
    {c : Invocation (deployment l s mode)} (small : desc.wire.size ≤ 300)
    (input : c.wire = desc.wire) (ok : c.Published last) :
    Decoded desc.wire last.regs.rax (atBase last.mem l.output.base) := by
  have status : last.regs.rax = outcomeStatus (ENRDecode.reference 10240 c.wire) := ok.status
  rw [input] at status
  apply decoder_decision small
  · rw [status]
    cases ENRDecode.reference 10240 desc.wire <;> rfl
  · intro r checked
    have raw := ok.success r (by rw [input]; exact checked)
    refine ⟨_,raw,OnAddNode.Slice.fromList (n := 3208) ?_⟩
    rw [octets_at,List.map_map]
    rfl

end Discv5.NodesRecord.X86_64
