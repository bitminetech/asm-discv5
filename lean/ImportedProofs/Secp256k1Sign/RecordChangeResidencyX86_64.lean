import ImportedProofs.Secp256k1Sign.RecordChangeFetchX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeRejoinX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : Cpu}

variable {initial : Cpu} {keep : Address → Prop}


open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
variable {exec : Address → Prop}

/-- The status test and all later wrapper instructions still fetch from the
    installed caller image after the entire nested signature execution. -/
theorem Rejoined.installed {a : NestedBuild l base (Change.next x req.writes)}
    {e : a.Environment} {tick v tr xs}
    (h : Rejoined (req := req) parent s a before saved capacity used e tick v tr xs)
    (d : Dock parent s a.cpu) (code : Installed exec parent a.cpu) :
    Installed exec parent (execute RecordBuild.X86_64.leave v) := by
  have cells := h.scheduled.2.2
  rw [d.link,BitVec.add_sub_cancel] at cells
  exact ⟨code.fit,fun j hj => (read8_of_cell _ (cells j hj)).trans (code.loaded j hj),code.executable⟩

end Discv5.RecordChange.X86_64
