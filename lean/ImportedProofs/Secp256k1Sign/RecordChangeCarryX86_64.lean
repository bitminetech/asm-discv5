import ImportedProofs.Secp256k1Sign.RecordChangeRetain
import ImportedProofs.Secp256k1Sign.RecordChangeStageX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeRejoinX86_64
import ImportedProofs.Secp256k1Sign.RecordChangePublishX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (Staged slots window read_count off_table)
open Discv5.EntrySet.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {s t : Cpu} {g : Grants} {live : Address → Prop}

open Discv5.RecordBuild.Change

theorem entry_retains {tr : List Event} (entry : Entry g s)
    (run : Completed s t tr)
    (off : ∀ a, live a → ¬(stack s).Contains a ∧ ¬(table s).Contains a) :
    Retained live s.mem.read t.mem.read := by
  intro a ha
  have frame := (_root_.X86_64.discv5_entry_set.equal.reference.1 g s t tr entry run).2.2.2.2
  exact frame a (off a ha).1 (off a ha).2

theorem endpoint_retains {tr : List SetEndpoint.X86_64.Event} (entry : SetEndpoint.X86_64.Entry g s)
    (run : SetEndpoint.X86_64.Completed g s t tr)
    (off : ∀ a, live a → ¬(SetEndpoint.X86_64.stack s).Contains a ∧ ¬(table s).Contains a) :
    Retained live s.mem.read t.mem.read := by
  intro a ha
  have frame := (_root_.X86_64.discv5_set_endpoint.equal.reference g s t tr entry run).1.2.2.2
  exact frame a (off a ha).1 (off a ha).2

section Emit
open Discv5.EmitRecord.X86_64

theorem publish_retains {grants : EmitRecord.X86_64.Grants} {actual : Nat}
    {tr : EmitRecord.X86_64.Transcript} (a : Publication grants actual s) (done : a.Done t tr)
    (off : ∀ q, live q → ¬LocalWrite s q ∧ ¬(actionBytes s).Contains q ∧ ¬(usedWord s).Contains q) :
    Retained live s.mem.read t.mem.read := by
  intro q hq
  obtain ⟨bs,sig,bytes,encoded,_,_,_⟩ := Resume.commit a.ordered a.valid a.val a.resumed rfl
  have h := (emit_completed a.entry done.1 bytes encoded a.room).2
  exact h q (off q hq).1 (off q hq).2.1 (off q hq).2.2

end Emit

section Build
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


theorem build_retains {a : NestedBuild l base (Change.next x req.writes)} {e : a.Environment}
    {tick v tr xs} (run : Rejoined (req := req) parent s a before saved capacity used e tick v tr xs)
    (off : ∀ q, live q → a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q) :
    Retained live a.cpu.mem.read (execute leave v).mem.read := by
  intro q hq
  exact Crypto.ARM64.Imported.read8_of_cell _ (run.frame q (off q hq).1 (off q hq).2)

end Build

end Discv5.RecordChange.X86_64
