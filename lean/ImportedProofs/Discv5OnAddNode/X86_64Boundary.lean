import ImportedProofs.Discv5OnAddNode.X86_64Disclosure
import ImportedProofs.Discv5OnAddNode.X86_64Protection
import ImportedProofs.Discv5OnAddNode.X86_64Pair
import Equal.Discv5CopyX86_64
import Equal.Discv5ENRDecodeX86_64
import Equal.Discv5NodeAddX86_64

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {s : Cpu} {mode : LinkLayout} {t : Cpu}
    {e : Entry l s mode} {f : Entry l t mode}
    {ba bb : List Copy.X86_64.Observation} {ea eb : List Observation} {u w : Cpu}

/-- Exact linked calls and the checked callee specifications for this ISA. -/
structure Links : Prop where
  copy : Equal Discv5.Copy.X86_64.requirements
  decode : Equal Discv5.ENRDecode.X86_64.requirements
  route : Equal Discv5.NodeAdd.X86_64.requirements
  allCalls : ∀ site : Site, callSiteMatches site = true

theorem links : Links :=
  ⟨_root_.X86_64.discv5_copy.equal, _root_.X86_64.discv5_enr_decode.equal,
    _root_.X86_64.discv5_node_add.equal, every_call_site_exact⟩

def LocalOnly : Prop :=
  ∀ i ∈ instructions, Discv5.NodeAdd.X86_64.platformSupported i = true

theorem local_only : LocalOnly :=
  List.all_eq_true.mp (show instructions.all Discv5.NodeAdd.X86_64.platformSupported = true by decide +kernel)

/-- Other callers retain their memory outside all loans, taking physical
    backing into account when the ISA models address translation. -/
def PeerFrame (l : Layout) (s t : Cpu) : Prop :=
  ∀ a, ¬Borrowed l a → t.mem.read a = s.mem.read a

theorem peer_frame (e : Entry l s mode) (frame : Confined l s t) :
    PeerFrame l s t := by
  intro a away
  apply frame a
  · exact fun h => away (.inl h)
  · exact fun h => away (.inr (.inl h))
  · exact fun h => away (.inr (.inr (.inl ((Layout.table_inside e.valid).2 a h))))
  · exact fun h => away (.inr (.inr (.inl ((Layout.timer_inside e.valid).2 a h))))

end Discv5.OnAddNode.X86_64
