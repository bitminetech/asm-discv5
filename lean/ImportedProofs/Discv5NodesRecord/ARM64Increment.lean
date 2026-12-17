import ImportedProofs.Discv5NodesRecord.ARM64Emit
import Proofs.Discv5NodesRecordARM64CountFrame

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.ARM64 (atBase)
open Arm64
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : State}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.ARM64 (reader)

variable {r : ENRDecode.CheckedRecord}

theorem Buffered.increment (resume : Buffered d s u r 99) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {idx : Nat} (slot : l.lookupIndex = some idx) (n : Address)
    (limit : peerCount (reader u) l.lookup ≤ 16)
    (data : (reader u).word l.found.base = n)
    (grant : u.mem.canRead l.found.base 8 = true)
    (write : u.mem.canWrite l.found.base 8 = true) :
    let t := counted l s.pc n u
    Replay s.pc (continuation s) u (countTrace l s.pc) t ∧
      Buffered d s t r 102 ∧ RowFrame l (reader t) (reader u) ∧
      lookupAt (reader t) l.lookup = {lookupAt (reader u) l.lookup with found := n+1#64} := by
  intro t
  have cursor : Cursor s 99 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have sep (z : Nat) (hz : z < 8) (hit : (callerCode s).Contains (l.found.base + BitVec.ofNat 64 z)) :
      False := (loan.code _ hit).state ⟨found_state v slot _ (Layout.found_byte v slot hz),
        .inr (.inr ⟨_,slot,.inl (Layout.found_byte v slot hz)⟩)⟩
  obtain ⟨path,pc⟩ := count_run (n := n) h.save cursor resume.lookup grant data write sep
  obtain ⟨kept,same,updated⟩ := count_frame v slot resume.retained n limit data
  have peer := same.peer v resume.peer
  exact ⟨path,⟨⟨resume.ok,
    resume.staging.keep v (fun a hit _ => same.workspace v a hit),
    same.resident v resume.ok resume.resident,kept,pc.pc,pc.live,
    resume.sp,peer.endpoint,resume.work,resume.request,resume.lookup,resume.platform,resume.fixed,
    resume.reads.trans (Reads.count l s.pc n u)⟩,
    resume.buffer,peer⟩,same,updated⟩

end Discv5.NodesRecord.ARM64
