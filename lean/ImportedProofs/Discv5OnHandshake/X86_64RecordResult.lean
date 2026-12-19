import ImportedProofs.Discv5OnHandshake.X86_64RecordEntry
import ImportedProofs.Discv5OnHandshake.RecordFrame

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout)
open OnAddNode (decoder_decision Slice)
open Crypto.X86_64 (byteView)
open X86 Discv5.Baseline
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation outcomeStatus octets_at)

theorem record_result {l : Layout} {i : Input} {base : Word} {last : Cpu} {mode : LinkLayout}
    {c : Invocation (deployment l base mode)} (small : i.record.size ≤ 300)
    (input : c.wire = i.record) (ok : c.Published last) :
    RecordResult l i last.regs.rax (byteView last.mem) := by
  have status : last.regs.rax = outcomeStatus (ENRDecode.reference 10240 c.wire) := ok.status
  rw [input] at status
  apply decoder_decision small
  · rw [status]
    cases ENRDecode.reference 10240 i.record <;> rfl
  · intro r checked
    have raw := ok.success r (by rw [input]; exact checked)
    refine ⟨_,raw,Slice.fromList (n := 3208) ?_⟩
    rw [octets_at,List.map_map]
    rfl

end Discv5.OnHandshake.X86_64
