import ImportedProofs.Discv5NodesRecord.ARM64Buffers
import ImportedProofs.Discv5OnAddNode.Decision

namespace Discv5.NodesRecord.ARM64
open Discv5.OnAddNode (RecordAt extent apart opposite word_at window_base Target observeBytes observe_succ word64)
open Discv5.OnAddNode (Decoded decoder_decision)
open Discv5.OnAddNode.ARM64 (atBase)
open Discv5.OnAddNode.ARM64 (load64)
open Arm64 Discv5.Baseline
open Discv5.ENRDecode.ARM64 (Invocation outcomeStatus)

private theorem observed (m : Memory) (a : Address) (n : Nat) :
    Copy.ARM64.readBytes m a n = observeBytes m.read8 a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Copy.ARM64.readBytes, observe_succ, ih]; rfl

theorem decoder_result {l : Layout} {desc : Descriptor l} {s last : State} {images : Binding}
    {c : Invocation (deployment l s images)} (small : desc.wire.size ≤ 300)
    (input : c.wire = desc.wire) (ok : c.Publication last) :
    Decoded desc.wire (last.readReg64 .x0) (atBase last.mem l.output.base) := by
  have ref : c.result = ENRDecode.reference 10240 desc.wire := by rw [Invocation.result,input]; rfl
  have status := ok.1
  have pub := ok.2.1
  rw [ref] at status pub
  apply decoder_decision small
  · rw [status]
    cases ENRDecode.reference 10240 desc.wire <;> rfl
  · intro r checked
    rw [checked] at pub
    obtain ⟨bytes,encoded,written⟩ := pub
    rw [observed] at written
    exact ⟨bytes,encoded,OnAddNode.Slice.fromList (n := 3208) written⟩

end Discv5.NodesRecord.ARM64
