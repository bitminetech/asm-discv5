import ImportedProofs.Secp256k1Sign.RecordChangeRetain
import ImportedProofs.Secp256k1Sign.RecordChangeStageRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeRejoinRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangePublishRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (Staged slots window read_count off_table)
open Discv5.EntrySet.RISCV64
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM (mappedBytes)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {s t : Machine} {p : Placement} {base : Address} {live : Address → Prop}

open Discv5.RecordBuild.Change

theorem entry_retains {tr : List Access} (entry : Entry p s base)
    (run : Completed base s t tr)
    (off : ∀ a, live a → ¬OwnsWrite p s (p.physical a)) :
    Retained live (view p s).byteAt (view p t).byteAt := by
  intro a ha
  have frame := (_root_.RISCV64.discv5_entry_set.equal.memorySafety p s base t tr entry run).2.2
  exact congrArg (fun b => b.getD 0) (frame _ (off a ha))

theorem endpoint_retains {tr : List SetEndpoint.RISCV64.Event} (entry : SetEndpoint.RISCV64.Entry p s base)
    (run : SetEndpoint.RISCV64.Completed p base s t tr)
    (off : ∀ a, live a → ¬SetEndpoint.RISCV64.OwnsPhysical p s (p.physical a)) :
    Retained live (view p s).byteAt (view p t).byteAt := by
  intro a ha
  have frame := (SetEndpoint.RISCV64.completed_reference entry run).2.1.outside
  exact congrArg (fun b => b.getD 0) (frame _ (off a ha))

section Emit
open Discv5.EmitRecord.RISCV64

theorem publish_retains {actual tr} (a : Publication p base actual s) (done : a.Done t tr)
    (off : ∀ q, live q → ¬privatePhysical p s (p.physical q) ∧ ¬outputPhysical p s (p.physical q)) :
    Retained live (view p s).byteAt (view p t).byteAt := by
  intro q hq
  obtain ⟨bs,sig,bytes,encoded,_,_,_⟩ := Resume.commit a.ordered a.valid a.val a.resumed rfl
  have h := (emit_completed a.entry done.1 a.mapped bytes encoded a.room).2
  exact congrArg (fun b => b.getD 0) (h _ (off q hq).1 (off q hq).2)

end Emit

section Build
open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {place : Copy.RISCV64.Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {start : CPU}


theorem build_retains {a : NestedBuild l layout place (Change.next x req.writes)} {e : a.Environment}
    {tick v out tr} (run : Rejoined (req := req) parent start a before saved capacity used e tick v out tr)
    (off : ∀ q, live q → a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q) :
    Retained live a.cpu.mem.read8 (RecordBuild.RISCV64.exitState v).mem.read8 := by
  intro q hq
  exact Crypto.ARM64.Imported.read8_of_cell _ (run.frame q (off q hq).1 (off q hq).2)

end Build

end Discv5.RecordChange.RISCV64
