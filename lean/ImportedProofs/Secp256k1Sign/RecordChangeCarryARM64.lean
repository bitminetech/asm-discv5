import ImportedProofs.Secp256k1Sign.RecordChangeRetain
import ImportedProofs.Secp256k1Sign.RecordChangeStageARM64
import ImportedProofs.Secp256k1Sign.RecordChangeRejoinARM64
import ImportedProofs.Secp256k1Sign.RecordChangePublishARM64

namespace Discv5.RecordChange.ARM64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (Staged slots window read_count off_table)
open Discv5.EntrySet.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {s t : State} {live : Address → Prop}

open Discv5.RecordBuild.Change

theorem entry_retains {tr : List Event} (entry : Entry s)
    (run : Completed s t tr)
    (off : ∀ a, live a → ¬(stack s).Contains a ∧ ¬(table s).Contains a) :
    Retained live s.mem.read8 t.mem.read8 := by
  intro a ha
  have frame := (_root_.ARM64.discv5_entry_set.equal.reference s t tr entry run).2.2.2.2
  exact Crypto.ARM64.Imported.read8_of_cell _ (frame a (off a ha).1 (off a ha).2)

theorem endpoint_retains {tr : List SetEndpoint.ARM64.Event} (entry : SetEndpoint.ARM64.Entry s)
    (run : SetEndpoint.ARM64.Completed s t tr)
    (off : ∀ a, live a → ¬(SetEndpoint.ARM64.stack s).Contains a ∧ ¬(table s).Contains a) :
    Retained live s.mem.read8 t.mem.read8 := by
  intro a ha
  have frame := (_root_.ARM64.discv5_set_endpoint.equal.reference s t tr entry run).1.2.2.2.outside
  exact Crypto.ARM64.Imported.read8_of_cell _ (frame a (off a ha).1 (off a ha).2)

section Emit
open Discv5.EmitRecord.ARM64

theorem publish_retains {actual tr} (a : Publication actual s) (done : a.Done t tr)
    (off : ∀ q, live q → ¬LocalWrite s q ∧ ¬(actionBytes s).Contains q ∧ ¬(usedWord s).Contains q) :
    Retained live s.mem.read8 t.mem.read8 := by
  intro q hq
  obtain ⟨bs,sig,bytes,encoded,_,_,_⟩ := Resume.commit a.ordered a.valid a.val a.resumed rfl
  have h := (emit_completed a.entry done.1 bytes encoded a.room).2
  exact Crypto.ARM64.Imported.read8_of_cell _ (h q (off q hq).1 (off q hq).2.1 (off q hq).2.2)

end Emit

section Build
open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}


theorem build_retains {a : NestedBuild l base (Change.next x req.writes)} {e : a.Environment}
    {tick v tr xs} (run : Rejoined (req := req) parent s a before saved capacity used e tick v tr xs)
    (off : ∀ q, live q → a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q) :
    Retained live a.cpu.mem.read8 (runDecoded leave v).mem.read8 := by
  intro q hq
  exact Crypto.ARM64.Imported.read8_of_cell _ (run.frame q (off q hq).1 (off q hq).2)

end Build

end Discv5.RecordChange.ARM64
