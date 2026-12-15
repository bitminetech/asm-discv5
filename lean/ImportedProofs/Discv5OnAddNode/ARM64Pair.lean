import ImportedProofs.Discv5OnAddNode.ARM64Public

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {s : State} {images : Binding} {t : State}
    {e : Entry l s images} {f : Entry l t images}
    {ba bb : List Copy.ARM64.Observation} {ea eb : List InstructionObservation} {u w : State}

theorem common_history (same : SameInput e f) :
    ∃ history left right, Complete e history left ∧ Complete f history right ∧
      history.wrapper l s = history.wrapper l t := by
  obtain ⟨ha,x,first⟩ := complete e
  obtain ⟨hb,y,second⟩ := complete f
  have eq := pair_history (pair_runs same first.run second.run)
  subst hb
  exact ⟨ha,x,y,first,second,wrapper_trace e f same.pc _⟩

end Discv5.OnAddNode.ARM64
