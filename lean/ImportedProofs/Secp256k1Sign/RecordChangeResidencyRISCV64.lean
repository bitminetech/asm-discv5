import ImportedProofs.Secp256k1Sign.RecordChangeFetchRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeRejoinRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {s : CPU}

variable {initial : CPU} {keep : Address → Prop}


open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)


/-- The status test and all later wrapper instructions still fetch from the
    installed caller image after the entire nested signature execution. -/
theorem Rejoined.installed {a : NestedBuild l layout p (Change.next x req.writes)}
    {e : a.Environment} {tick v out tr}
    (h : Rejoined (req := req) parent s a before saved capacity used e tick v out tr)
    (d : Dock parent s a.cpu) (code : Installed parent a.cpu) :
    Installed parent (RecordBuild.RISCV64.exitState v) := by
  have cells := h.scheduled.2.2
  rw [d.link,BitVec.add_sub_cancel] at cells
  let q := RecordBuild.RISCV64.exitState v
  have len : image.length = RecordChange.RISCV64.bytes.length := List.length_map _
  rw [← len] at cells
  refine ⟨code.fit,code.aligned,fun j hj => (read8_of_cell _ (cells j hj)).trans (code.bytes j hj),?_⟩
  apply (allPerm_true_iff _ (·.x) _ _).mpr
  intro j hj
  have perm : q.mem.perm (parent + BitVec.ofNat 64 j) =
      a.cpu.mem.perm (parent + BitVec.ofNat 64 j) := by
    unfold Arm64.Memory.perm
    rw [show q.mem.cells _ = _ from cells j hj]
  change (q.mem.perm _).x = true
  rw [perm]
  exact (allPerm_true_iff _ (·.x) _ _).mp code.executable j hj

end Discv5.RecordChange.RISCV64
