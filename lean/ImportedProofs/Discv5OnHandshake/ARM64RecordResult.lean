import ImportedProofs.Discv5OnHandshake.ARM64RecordEntry
import ImportedProofs.Discv5OnHandshake.RecordFrame

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout)
open OnAddNode (decoder_decision Slice observeBytes observe_succ)
open OnAddNode.ARM64 (Binding)
open Arm64 Discv5.Baseline
open Discv5.ENRDecode.ARM64 (Invocation outcomeStatus)

private theorem observed (m : Memory) (a : Address) (n : Nat) :
    Copy.ARM64.readBytes m a n = observeBytes m.read8 a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Copy.ARM64.readBytes, observe_succ, ih]; rfl

theorem record_result {l : Layout} {i : Input} {base : Word} {last : State} {images : Binding}
    {c : Invocation (deployment l base images)} (small : i.record.size ≤ 300)
    (input : c.wire = i.record) (ok : c.Publication last) :
    RecordResult l i (last.readReg64 .x0) last.mem := by
  have ref : c.result = ENRDecode.reference 10240 i.record := by rw [Invocation.result,input]; rfl
  have status := ok.1
  have pub := ok.2.1
  rw [ref] at status pub
  apply decoder_decision small
  · rw [status]
    cases ENRDecode.reference 10240 i.record <;> rfl
  · intro r checked
    rw [checked] at pub
    obtain ⟨bytes,encoded,written⟩ := pub
    rw [observed] at written
    exact ⟨bytes,encoded,Slice.fromList (n := 3208) written⟩

end Discv5.OnHandshake.ARM64
