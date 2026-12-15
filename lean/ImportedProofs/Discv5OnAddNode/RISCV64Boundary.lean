import ImportedProofs.Discv5OnAddNode.RISCV64Disclosure
import ImportedProofs.Discv5OnAddNode.RISCV64Protection
import ImportedProofs.Discv5OnAddNode.RISCV64Pair
import Equal.Discv5CopyRISCV64
import Equal.Discv5ENRDecodeRISCV64
import Equal.Discv5NodeAddRISCV64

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

/-- Exact linked calls and the checked callee specifications for this ISA. -/
structure Links : Prop where
  copy : Equal Discv5.Copy.RISCV64.requirements
  decode : Equal Discv5.ENRDecode.RISCV64.requirements
  route : Equal Discv5.NodeAdd.RISCV64.requirements
  allCalls : ∀ site ∈ sites, callSiteMatches site = true

theorem links : Links :=
  ⟨_root_.RISCV64.discv5_copy.equal, _root_.RISCV64.discv5_enr_decode.equal,
    _root_.RISCV64.discv5_node_add.equal, fun _ h => every_call_site_exact h⟩

def ordinary : instruction → Bool
  | .UTYPE _ | .ITYPE _ | .RTYPE _ | .SHIFTIOP _ | .LOAD _ | .STORE _
  | .BTYPE _ | .JAL _ | .JALR _ => true
  | _ => false

def LocalOnly : Prop :=
  ∀ site ∈ sites, ordinary site.scalar = true ∧
    execute site.instr = Discv5.NodeFind.RISCV64.executeScalar site.scalar

theorem local_only : LocalOnly := by
  have audit : sites.all (fun site => ordinary site.scalar) = true := by decide +kernel
  exact fun site h => ⟨List.all_eq_true.mp audit site h,scalar_of_site h⟩

/-- Other callers retain their memory outside all loans, taking physical
    backing into account when the ISA models address translation. -/
def PeerFrame (l : Layout) (p : Placement) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ b, a = p.physical b → ¬Borrowed l b) → t.mem[a.toNat]? = s.mem[a.toNat]?

theorem peer_frame (e : Entry l p base s linked) (frame : Confined l p s t) :
    PeerFrame l p s t := by
  intro a away
  apply frame a
  · intro b eq
    exact ⟨fun h => away b eq (.inl h), fun h => away b eq (.inr (.inl h))⟩
  · intro b eq
    have outside : ¬l.stateRegion.Contains b := fun h => away b eq (.inr (.inr (.inl h)))
    exact ⟨fun h => outside ((Layout.table_inside e.valid).2 b h),
      fun h => outside ((Layout.timer_inside e.valid).2 b h)⟩

end Discv5.OnAddNode.RISCV64
