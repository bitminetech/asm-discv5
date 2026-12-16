import Equal.Discv5CopyRISCV64
import ImportedProofs.Discv5NodesRecord.RISCV64Buffered

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {r : ENRDecode.CheckedRecord}

open Discv5.OnAddNode (Target)
open Discv5.NodeAdd.RISCV64 (copyPlacement)

theorem Checkpoint.stage_pair (resume : Checkpoint d p base s u r 96) (v : l.Valid)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1)
    (distinct : ∀ a b, l.workspace.Contains a → l.view.Contains b → p.physical a = p.physical b → a = b)
    (apart : ∀ a b, FixedByte l a → l.view.Contains b → p.physical b ≠ p.physical a)
    (load : StageLoad l p s base) :
    let a := sendIdentifier l base u
    Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) a ∧
    ∃ mid first, BodyReplay base (link s) u (identifierTrace base) a ∧
      Copy.RISCV64.Call (childPC base .copy) a mid first ∧ first.length = Target.riscv64.copySteps 32 ∧
      let b := sendKey l base mid
      Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) b ∧
      ∃ t second, BodyReplay base (link s) mid (keyTrace base) b ∧
        Copy.RISCV64.Call (childPC base .copy) b t second ∧ second.length = Target.riscv64.copySteps 33 ∧
        Buffered d p base s t r 111 ∧ Unchanged l (reader p t) (reader p u) := by
  have first := Checkpoint.stage_identifier RISCV64.discv5_copy.equal resume v h loan aligned distinct apart load
  generalize sendIdentifier l base u = child at first ⊢
  obtain ⟨entry,mid,tr,path,done,steps,next,buffer,stable,effect⟩ := first
  refine ⟨entry,mid,tr,path,done,steps,?_⟩
  have second := Checkpoint.stage_key RISCV64.discv5_copy.equal next v h loan buffer aligned distinct apart load
  generalize sendKey l base mid = key at second ⊢
  obtain ⟨entry',t,tr',path',done',steps',finish,buffer',stable',effect'⟩ := second
  exact ⟨entry',t,tr',path',done',steps',Buffered.of_copies v resume finish buffer' effect effect',
    stable'.trans stable⟩

end Discv5.NodesRecord.RISCV64
