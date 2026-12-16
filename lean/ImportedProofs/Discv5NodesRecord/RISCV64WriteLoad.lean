import ImportedProofs.Discv5NodesRecord.RISCV64Screen
import ImportedProofs.Discv5NodesRecord.RISCV64StagePair
import ImportedProofs.Discv5NodesRecord.RISCV64Finish
import ImportedProofs.Discv5NodesRecord.RISCV64Commit
import ImportedProofs.Discv5NodesRecord.RISCV64Increment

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

/-- The optional lookup needs a queue loan and a writable counter only
    when the caller supplied a lookup slot. -/
structure LookupLoad (l : Layout) (p : Placement) (base : Address) (s : Machine) where
  ready : QueueReady l (reader p s)
  findPC : Sail.BitVec.access (childPC base .find) 0 = 0#1
  emitPC : Sail.BitVec.access (childPC base .emit) 0 = 0#1
  insertPC : Sail.BitVec.access (childPC base .insert) 0 = 0#1
  stackApart : ∀ a b, DataByte l a → l.childStack.Contains b → p.physical a ≠ p.physical b
  emitApart : ∀ a b, l.workspace.Contains a ∨ l.stateRegion.Contains a →
    l.childStack.Contains b ∨ l.actions.Contains b → p.physical a ≠ p.physical b
  find : FindLoad l p s base
  emit : EmitLoad l p s base
  counter : ∀ t, Live p s t → WordRead p (put t .nextPC (fallPC base 118)) l.found.base
  update : ∀ t, Live p s t → ∀ n, OrdinaryWordWrite (put (raised base n t) .nextPC (fallPC base 120))
    l.found.base (p.physical l.found.base)
  cont : Contiguous p l.found.base
  distinct : ∀ a b, DataByte l a → l.found.Contains b → p.physical a = p.physical b → a = b
  normal : ∀ a, l.found.Contains a → p.ordinary (p.physical a)
  unique : ∀ a b, DataByte l a → l.candidates.Contains b → p.physical a = p.physical b → a = b
  insert : InsertLoad l p s base

structure WriteLoad {l : Layout} (d : Descriptor l) (p : Placement) (base : Address) (s : Machine) where
  text : l.ProtectedText (callerCode base)
  copyPC : Sail.BitVec.access (childPC base .copy) 0 = 0#1
  distinct : ∀ a b, l.workspace.Contains a → l.view.Contains b → p.physical a = p.physical b → a = b
  stage : StageLoad l p s base
  separate : ∀ a b, VisibleByte l a → l.childStack.Contains b ∨ l.stateRegion.Contains b →
    p.physical a = p.physical b → a = b
  nodePC : Sail.BitVec.access (childPC base .addNode) 0 = 0#1
  route : RoutingLoad l d.wire (callerCode base) p s base
  lookup : ∀ idx, l.lookupIndex = some idx → LookupLoad l p base s

theorem Checkpoint.prepare (resume : Checkpoint d p base s u r 96)
    (e : FrontLoad d p base s linked) (g : AdmitLoad l p base s) (w : WriteLoad d p base s)
    (before : Unchanged l (reader p u) (reader p s)) :
    let a := sendIdentifier l base u
    Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) a ∧
    ∃ mid first, BodyReplay base (link s) u (identifierTrace base) a ∧
      Copy.RISCV64.Call (childPC base .copy) a mid first ∧ first.length = Target.riscv64.copySteps 32 ∧
      let b := sendKey l base mid
      Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) b ∧
      ∃ t second, BodyReplay base (link s) mid (keyTrace base) b ∧
        Copy.RISCV64.Call (childPC base .copy) b t second ∧ second.length = Target.riscv64.copySteps 33 ∧
        Buffered d p base s t r 111 ∧ Unchanged l (reader p t) (reader p s) := by
  have apart (a b : Address) (fixed : FixedByte l a) (hit : l.view.Contains b)
      (eqAddr : p.physical b = p.physical a) : False := by
    have same := g.distinct a b fixed ((Layout.view_inside e.valid).2 b hit) eqAddr.symm
    exact fixed.view e.valid (same.symm ▸ hit)
  obtain ⟨aReady,mid,first,path,copied,len,bReady,t,second,tail,done,count,next,same⟩ :=
    resume.stage_pair e.valid e.header e.returnSite w.copyPC w.distinct apart w.stage
  exact ⟨aReady,mid,first,path,copied,len,bReady,t,second,tail,done,count,next,same.trans before⟩

end Discv5.NodesRecord.RISCV64
