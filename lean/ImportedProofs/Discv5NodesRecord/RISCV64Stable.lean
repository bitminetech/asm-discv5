import ImportedProofs.Discv5NodesRecord.RISCV64Endpoint

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {r : ENRDecode.CheckedRecord}

open Discv5.Bucket.RISCV64 (stack)

theorem DecodeResume.unchanged (resume : DecodeResume d p base s u) (v : l.Valid)
    (h : HeaderEntry l p s base)
    (distinct : ∀ a b, FixedByte l a → l.workspace.Contains b → p.physical a = p.physical b → a = b)
    (separate : ∀ a b, FixedByte l a → l.childStack.Contains b ∨ (stack s).Contains b →
      p.physical a ≠ p.physical b) : Unchanged l (reader p u) (reader p s) := by
  intro a hit
  have fixed : FixedByte l a := hit
  have apart {reg : Region} (inside : OnAddNode.Inside reg l.workspace) (out : ¬reg.Contains a)
      (b : Address) (hb : reg.Contains b) : p.physical a ≠ p.physical b :=
    fun eq => out ((distinct a b fixed (inside.2 b hb) eq).symm ▸ hb)
  have away : ¬decoderRAM l p (p.physical a) := by
    rintro ⟨b,hb,eq⟩
    rcases hb with sc|o|stk
    · exact apart (Layout.decoder_inside v) (fixed.decoder v) b sc eq
    · exact apart (Layout.output_inside v) (fixed.output v) b o eq
    · exact separate a b fixed (.inl stk) eq
  have frame := resume.frame (p.physical a) (apart (Layout.record_inside v) (fixed.record v)) away
  have unchanged := frame.trans ((setup h.save).2.outside _ (fun ⟨b,k,eq⟩ =>
    separate a b fixed (.inr k) eq))
  exact congrArg (fun o : Option (BitVec 8) => o.getD 0) unchanged

theorem request_inputs {q : Request} (v : l.Valid) (init : Initial l (reader p s) q)
    (before : Unchanged l (reader p u) (reader p s)) :
    LogDistance.RISCV64.readNodeId (view p u) l.request.base = q.responder ∧
    RequestAt l (reader p u).byte q ∧
    (reader p u).word (l.workspace.base+8#64) = l.state ∧
    (reader p u).node l.selfId.base = (inputAt l (reader p s) q).table.localId :=
  ⟨(before.request v init).1,(before.request v init).2,before.routing.table v init⟩

end Discv5.NodesRecord.RISCV64
