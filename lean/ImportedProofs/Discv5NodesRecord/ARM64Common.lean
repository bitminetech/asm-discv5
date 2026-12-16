import ImportedProofs.Discv5NodesRecord.ARM64Wrapper

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}


variable {e : Entry l s images} {f : Entry l t images} {w : State}

theorem PairedTrace.identical {ha hb : History l} (pair : PairedTrace e f ha hb) :
    ha = hb := by
  cases pair with
  | bytes | large => rfl
  | rejected _ _ _ _ _ paired | checked _ _ _ _ _ paired =>
    unfold PairedCall at paired
    rw [paired]

/-- A shared history includes every nested observation and the actual
    bounded executions from both input machines. -/
theorem common_history (same : SameInput e f) :
    ∃ history left right, Run e history left ∧ Run f history right ∧
      Complete e history left ∧ Complete f history right ∧
      History.wrapper s e.request history = History.wrapper t f.request history := by
  obtain ⟨ha,x,one⟩ := terminate e
  obtain ⟨hb,y,two⟩ := terminate f
  have pair := pair_runs same one two
  cases pair.identical
  exact ⟨_,x,y,one,two,one.correct,two.correct,pair.wrapper same⟩

end Discv5.NodesRecord.ARM64
