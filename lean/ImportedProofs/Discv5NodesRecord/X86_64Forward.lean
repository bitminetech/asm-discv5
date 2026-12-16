import ImportedProofs.Discv5NodesRecord.X86_64Terminal

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}

structure ForwardHistory where
  id : List Copy.X86_64.Observation
  key : List Copy.X86_64.Observation
  lookup : LookupHistory
  nodes : List NodeAdd.X86_64.Access

def ForwardHistory.nested (h : ForwardHistory) :=
  h.id.length + h.key.length + h.lookup.nested + h.nodes.length

def ForwardHistory.wrapper (l : Layout) (s : Cpu) (h : ForwardHistory) : List Access :=
  identifierTrace l s.rip ++ keyTrace l s.rip ++ h.lookup.wrapper l s ++
    addTrace l s.rip ++ finishTrace s

def forwardLimit := Target.x86_64.copySteps 32 + Target.x86_64.copySteps 33 + lookupLimit + Target.x86_64.nodeSteps

def ForwardRun (r : ENRDecode.CheckedRecord) (w : WriteLoad d s)
    (u : Cpu) (history : ForwardHistory) (out : Cpu) : Prop :=
    let a := sendIdentifier l s.rip u
    Copy.X86_64.Entry w.stageGrant a ∧
    ∃ mid, Replay s.rip (continuation s) u (identifierTrace l s.rip) a ∧
      Copy.X86_64.Completed a mid history.id ∧ history.id.length = Target.x86_64.copySteps 32 ∧
      let b := sendKey l s.rip mid
      Copy.X86_64.Entry w.stageGrant b ∧
      ∃ t, Replay s.rip (continuation s) mid (keyTrace l s.rip) b ∧
        Copy.X86_64.Completed b t history.key ∧ history.key.length = Target.x86_64.copySteps 33 ∧
        Buffered d s t r 78 ∧ Unchanged l (reader t) (reader s) ∧
        ∃ z, Selection r w t history.lookup z ∧ Terminal r w z history.nodes out

variable {w : WriteLoad d s} {history : ForwardHistory}

theorem Checkpoint.forward_run (resume : Checkpoint d s u r 69)
    (e : FrontLoad d s mode) (w : WriteLoad d s)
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
    (e : FrontLoad d s mode) (init : Initial l (reader s) q)
    (forward : Forward (inputAt l (reader s) q) r) :
    history.nested ≤ forwardLimit ∧
    ∃ z, Routed d s r q history.lookup z history.nodes t := by
  obtain ⟨_,_,_,_,len,_,_,_,_,count,_,_,z,choice,terminal⟩ := run
  have settled := choice.settled e.valid e.header init forward
  have done := terminal.correct settled e init forward
  exact ⟨Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_of_eq len) (Nat.le_of_eq count))
    settled.bound) done.bound,z,done⟩

end Discv5.NodesRecord.X86_64
