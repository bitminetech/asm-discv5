import ImportedProofs.Discv5OnNodes.StageMap
import ImportedProofs.Discv5OnNodes.ARM64StageEnd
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


open OnNodes (stageMap)

def StagedResult (l : Layout) (s t : State) :=
  ∀ p, l.record.Contains p → t.mem.read8 p =
    (stageMap l.record.base s.mem l.descriptor).read8 p

theorem StageBytes.result (h : StageBytes d s t.mem) (small : d.wire.size ≤ 300) :
    StagedResult l s t := by
  intro p hit
  simp only [stageMap,d.descriptor,d.view.wire,if_pos (show (d.view.header ++ d.view.payload).size ≤ 300 from small)]
  exact h p hit

theorem skip_stage (v : l.Valid) (skip : stageMap l.record.base s.mem l.descriptor = s.mem)
    (frame : ∀ p, ¬l.saved.Contains p → t.mem.cells p = s.mem.cells p) :
    StagedResult l s t := by
  intro p hit
  rw [skip,Memory.read8,Memory.read8,frame p (fun h =>
    Layout.record_stack v p hit ((Layout.stack_partition v).1.2 p h))]

theorem Run.staging {history} (run : Run e history t) : StagedResult l s t := by
  cases run with
  | bytes kind body =>
    obtain ⟨b,wire⟩ := e.bytes kind
    obtain ⟨_,z,path,_,_,_,_,_,_,_,frame,_⟩ := skip e.valid e.header wire
    rw [fixed_steps body path rfl]
    exact skip_stage e.valid (by rw [stageMap,wire];rfl) frame
  | @large desc _ kind big body =>
    have item := e.list desc kind
    obtain ⟨_,z,path,_,_,_,_,_,_,_,frame,_⟩ :=
      Discv5.NodesRecord.ARM64.large e.valid e.header desc item.readLength item.length big
    rw [fixed_steps body path rfl]
    rw [desc.size e.valid] at big
    apply skip_stage e.valid _ frame
    simp only [stageMap,desc.descriptor,desc.view.wire,if_neg (Nat.not_le.mpr big)]
  | rejected kind small first bad body =>
    obtain ⟨_,z,path,_,_,_,mem,_⟩ :=
      first.resumed.reject e.valid e.header ((e.list _ kind).load small).e.returnSite bad
    rw [fixed_steps body path rfl]
    apply StageBytes.result _ small
    rw [mem]
    exact first.staged
  | checked kind small _ _ _ _ visit =>
    exact StageBytes.result (visit.staged ((e.list _ kind).load small).e e.init) small

end Discv5.NodesRecord.ARM64
