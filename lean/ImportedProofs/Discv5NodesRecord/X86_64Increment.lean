import ImportedProofs.Discv5NodesRecord.X86_64Emit
import Proofs.Discv5NodesRecordX86_64CountFrame

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.X86_64 (atBase)
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

open Discv5.OnAddNode (RecordAt Published selected)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

open Discv5.OnAddNode.X86_64 (reader)

variable {r : ENRDecode.CheckedRecord}

theorem Buffered.increment (resume : Buffered d s u r 87) (v : l.Valid)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    {idx : Nat} (slot : l.lookupIndex = some idx) (n : Address)
    (limit : peerCount (reader u) l.lookup ≤ 16)
    (data : (reader u).word l.found.base = n) :
    let t := counted l s.rip n u
    Replay s.rip (continuation s) u (countTrace l s.rip) t ∧
      Buffered d s t r 88 ∧ RowFrame l (reader t) (reader u) ∧
      lookupAt (reader t) l.lookup = {lookupAt (reader u) l.lookup with found := n+1#64} := by
  have cursor : Cursor s 87 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  have sep (z : Nat) (hz : z < 8) (hit : (callerCode s).Contains (l.found.base + BitVec.ofNat 64 z)) :
      False := (loan.code _ hit).state ⟨found_state v slot _ (Layout.found_byte v slot hz),
        .inr (.inr ⟨_,slot,.inl (Layout.found_byte v slot hz)⟩)⟩
  obtain ⟨path,pc⟩ := count_run (n := n) h.save cursor resume.lookup data sep
  have stable : (scanFrame (counted l s.rip n u)).2 = (scanFrame u).2 := rfl
  have effect := count_frame v slot resume.retained n limit data
  dsimp only at effect ⊢
  generalize counted l s.rip n u = t at path pc effect stable ⊢
  obtain ⟨kept,same,updated⟩ := effect
  simp only [scanFrame,Prod.mk.injEq] at stable
  obtain ⟨sp,req,row,buf,work,platform⟩ := stable
  have peer := same.peer v resume.peer
  exact ⟨path,⟨⟨resume.ok,same.resident v resume.ok resume.resident,kept,pc.pc,pc.live,
    sp.trans resume.sp,peer.endpoint,work.trans resume.work,req.trans resume.request,row.trans resume.lookup,
    (platform_of_node platform).trans resume.platform⟩,buf.trans resume.buffer,peer⟩,same,updated⟩

end Discv5.NodesRecord.X86_64
