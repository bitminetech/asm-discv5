import ImportedProofs.Discv5NodesRecord.ARM64DistanceTrace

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


variable {v y z : State} {w : WriteLoad d s} {w' : WriteLoad d t}

private theorem identifier_public (l : Layout) {s t : State} {u v : State} (pc : s.pc = t.pc)
    (sp : u.sp = v.sp) :
    Copy.ARM64.PublicEq (sendIdentifier l s.pc u) (sendIdentifier l t.pc v) := by
  rw [pc]
  exact ⟨rfl,rfl,rfl,rfl,sp,rfl⟩

private theorem key_public (l : Layout) {s t : State} {u v : State} (pc : s.pc = t.pc)
    (sp : u.sp = v.sp) :
    Copy.ARM64.PublicEq (sendKey l s.pc u) (sendKey l t.pc v) := by
  rw [pc]
  exact ⟨rfl,rfl,rfl,rfl,sp,rfl⟩

theorem ForwardRun.stage_trace {ha hb : ForwardHistory} (pc : s.pc = t.pc)
    (sp : u.sp = v.sp)
    (a : ForwardRun r w u ha y) (b : ForwardRun r w' v hb z) :
    ha.id = hb.id ∧ ha.key = hb.key := by
  obtain ⟨ea,ma,_,da,_,ka,_,_,sa,_⟩ := a
  obtain ⟨eb,mb,_,db,_,kb,_,_,sb,_⟩ := b
  have pair := ARM64.discv5_copy.equal.publicTrace
  have abi := ARM64.discv5_copy.equal.abi
  simp only [Copy.ARM64.requirements] at pair abi
  have first := identifier_public l pc sp
  have stack : ma.sp = mb.sp := by
    have left := congrArg State.sp (abi _ _ _ ea da).2
    have right := congrArg State.sp (abi _ _ _ eb db).2
    exact left.trans (first.sp.trans right.symm)
  exact ⟨(pair _ _ _ _ _ _ ea eb first da db).1,
    (pair _ _ _ _ _ _ ka kb (key_public l pc stack) sa sb).1⟩

end Discv5.NodesRecord.ARM64
