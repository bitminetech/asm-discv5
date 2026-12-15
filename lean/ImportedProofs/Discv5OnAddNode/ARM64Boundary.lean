import ImportedProofs.Discv5OnAddNode.ARM64Disclosure
import ImportedProofs.Discv5OnAddNode.ARM64Protection
import ImportedProofs.Discv5OnAddNode.ARM64Pair
import Equal.Discv5CopyARM64
import Equal.Discv5ENRDecodeARM64
import Equal.Discv5NodeAddARM64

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

/-- Exact linked calls and the checked callee specifications for this ISA. -/
structure Links : Prop where
  copy : Equal Discv5.Copy.ARM64.requirements
  decode : Equal Discv5.ENRDecode.ARM64.requirements
  route : Equal Discv5.NodeAdd.ARM64.requirements
  allCalls : ∀ i : Site, linkedCall i = true
  targets : ∀ base, ∀ {i callee delta}, (i,callee,delta) ∈ callSites →
    instructions[i.val]! = .bl delta ∧ childAt i = some callee ∧ sitePC base i+delta = childPC base callee

theorem links : Links :=
  ⟨_root_.ARM64.discv5_copy.equal, _root_.ARM64.discv5_enr_decode.equal,
    _root_.ARM64.discv5_node_add.equal, every_call_linked,call_destination⟩

def LocalOnly : Prop :=
  ∀ i ∈ instructions, Discv5.NodeFind.ARM64.hasLocalEffectsOnly i = true

theorem local_only : LocalOnly :=
  List.all_eq_true.mp (show instructions.all Discv5.NodeFind.ARM64.hasLocalEffectsOnly = true by decide +kernel)

/-- Other callers retain their memory outside all loans, taking physical
    backing into account when the ISA models address translation. -/
def PeerFrame (l : Layout) (s t : State) : Prop :=
  ∀ a, ¬Borrowed l a → t.mem.cells a = s.mem.cells a

theorem peer_frame (e : Entry l s images) (frame : Confined l s t) :
    PeerFrame l s t := by
  intro a away
  apply frame a
  · exact fun h => away (.inl h)
  · exact fun h => away (.inr (.inl h))
  · exact fun h => away (.inr (.inr (.inl ((Layout.table_inside e.valid).2 a h))))
  · exact fun h => away (.inr (.inr (.inl ((Layout.timer_inside e.valid).2 a h))))

end Discv5.OnAddNode.ARM64
