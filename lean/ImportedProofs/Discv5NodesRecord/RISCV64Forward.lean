import ImportedProofs.Discv5NodesRecord.RISCV64Terminal

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}

structure ForwardHistory where
  id : List Copy.RISCV64.Access
  key : List Copy.RISCV64.Access
  lookup : LookupHistory
  nodes : List Access

def ForwardHistory.nested (h : ForwardHistory) :=
  h.id.length + h.key.length + h.lookup.nested + h.nodes.length

def ForwardHistory.wrapper (l : Layout) (s : Machine) (base : Address) (h : ForwardHistory) : List Access :=
  identifierTrace base ++ keyTrace base ++ h.lookup.wrapper l base ++
    addTrace base ++ exitTrace s base

def forwardLimit := Target.riscv64.copySteps 32 + Target.riscv64.copySteps 33 + lookupLimit + Target.riscv64.nodeSteps

def ForwardRun (r : ENRDecode.CheckedRecord) (w : WriteLoad d p base s)
    (u : Machine) (history : ForwardHistory) (out : Machine) : Prop :=
    let a := sendIdentifier l base u
    Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) a ∧
    ∃ mid, BodyReplay base (link s) u (identifierTrace base) a ∧
      Copy.RISCV64.Call (childPC base .copy) a mid history.id ∧ history.id.length = Target.riscv64.copySteps 32 ∧
      let b := sendKey l base mid
      Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) b ∧
      ∃ t, BodyReplay base (link s) mid (keyTrace base) b ∧
        Copy.RISCV64.Call (childPC base .copy) b t history.key ∧ history.key.length = Target.riscv64.copySteps 33 ∧
        Buffered d p base s t r 111 ∧ Unchanged l (reader p t) (reader p s) ∧
        ∃ z, Selection r w t history.lookup z ∧ Terminal r w z history.nodes out

variable {w : WriteLoad d p base s} {history : ForwardHistory}

theorem Checkpoint.forward_run (resume : Checkpoint d p base s u r 96)
    (e : FrontLoad d p base s linked) (g : AdmitLoad l p base s) (w : WriteLoad d p base s)
    (init : Initial l (reader p s) q) (forward : Forward (inputAt l (reader p s) q) r)
    (before : Unchanged l (reader p u) (reader p s)) :
    ∃ history out, ForwardRun r w u history out := by
  obtain ⟨aReady,mid,first,path,copied,len,bReady,t,second,tail,done,count,next,same⟩ :=
    resume.prepare e g w before
  obtain ⟨lookup,z,choice⟩ := next.select_peer e w init forward same
  obtain ⟨events,out,terminal,_⟩ :=
    (choice.settled e.valid e.header init forward).terminate e w init forward
  exact ⟨⟨first,second,lookup,events⟩,out,aReady,mid,path,copied,len,bReady,t,tail,
    done,count,next,same,z,choice,terminal⟩

theorem ForwardRun.correct (run : ForwardRun r w u history t)
    (e : FrontLoad d p base s linked) (init : Initial l (reader p s) q)
    (forward : Forward (inputAt l (reader p s) q) r) :
    history.nested ≤ forwardLimit ∧
    ∃ z, Routed d p base s r q history.lookup z history.nodes t := by
  obtain ⟨_,_,_,_,len,_,_,_,_,count,_,_,z,choice,terminal⟩ := run
  have settled := choice.settled e.valid e.header init forward
  have done := terminal.correct settled e init forward
  exact ⟨Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_of_eq len) (Nat.le_of_eq count))
    settled.bound) done.bound,z,done⟩

end Discv5.NodesRecord.RISCV64
