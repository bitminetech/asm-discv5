import ImportedProofs.Discv5NodesRecord.ARM64Terminal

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

structure ForwardHistory where
  id : List Copy.ARM64.Observation
  key : List Copy.ARM64.Observation
  lookup : LookupHistory
  nodes : List NodeAdd.ARM64.Event

def ForwardHistory.nested (h : ForwardHistory) :=
  h.id.length + h.key.length + h.lookup.nested + h.nodes.length

def ForwardHistory.wrapper (l : Layout) (s : State) (h : ForwardHistory) : List Access :=
  identifierTrace s.pc ++ keyTrace s.pc ++ h.lookup.wrapper l s ++
    addTrace s.pc ++ finishTrace s

def forwardLimit := Target.arm64.copySteps 32 + Target.arm64.copySteps 33 + lookupLimit + Target.arm64.nodeSteps

def ForwardRun (r : ENRDecode.CheckedRecord) (w : WriteLoad d s)
    (u : State) (history : ForwardHistory) (out : State) : Prop :=
    let a := sendIdentifier l s.pc u
    Copy.ARM64.Entry a ∧
    ∃ mid, Replay s.pc (continuation s) u (identifierTrace s.pc) a ∧
      Copy.ARM64.Completed a mid history.id ∧ history.id.length = Target.arm64.copySteps 32 ∧
      let b := sendKey l s.pc mid
      Copy.ARM64.Entry b ∧
      ∃ t, Replay s.pc (continuation s) mid (keyTrace s.pc) b ∧
        Copy.ARM64.Completed b t history.key ∧ history.key.length = Target.arm64.copySteps 33 ∧
        Buffered d s t r 92 ∧ Unchanged l (reader t) (reader s) ∧
        ∃ z, Selection r w t history.lookup z ∧ Terminal r w z history.nodes out

variable {w : WriteLoad d s} {history : ForwardHistory}

theorem Checkpoint.forward_run (resume : Checkpoint d s u r 80)
    (e : FrontLoad d s images) (w : WriteLoad d s)
    (init : Initial l (reader s) q) (forward : Forward (inputAt l (reader s) q) r)
    (before : Unchanged l (reader u) (reader s)) :
    ∃ history out, ForwardRun r w u history out := by
  obtain ⟨aReady,mid,first,path,copied,len,bReady,t,second,tail,done,count,next,same⟩ :=
    resume.prepare e w before
  obtain ⟨lookup,z,choice⟩ := next.select_peer e w init forward same
  obtain ⟨events,out,terminal,_⟩ :=
    (choice.settled e.valid e.header init forward).terminate e w init forward
  exact ⟨⟨first,second,lookup,events⟩,out,aReady,mid,path,copied,len,bReady,t,tail,
    done,count,next,same,z,choice,terminal⟩

theorem ForwardRun.correct (run : ForwardRun r w u history t)
    (e : FrontLoad d s images) (init : Initial l (reader s) q)
    (forward : Forward (inputAt l (reader s) q) r) :
    history.nested ≤ forwardLimit ∧
    ∃ z, Routed d s r q history.lookup z history.nodes t := by
  obtain ⟨_,_,_,_,len,_,_,_,_,count,_,_,z,choice,terminal⟩ := run
  have settled := choice.settled e.valid e.header init forward
  have done := terminal.correct settled e init forward
  exact ⟨Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_of_eq len) (Nat.le_of_eq count))
    settled.bound) done.bound,z,done⟩

end Discv5.NodesRecord.ARM64
