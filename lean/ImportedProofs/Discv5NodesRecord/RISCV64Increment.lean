import ImportedProofs.Discv5NodesRecord.RISCV64Emit
import Proofs.Discv5NodesRecordRISCV64CountFrame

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

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

theorem Buffered.increment (resume : Buffered d p base s u r 118) (v : l.Valid)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    {idx : Nat} (slot : l.lookupIndex = some idx) (n : Address)
    (limit : peerCount (reader p u) l.lookup ≤ 16)
    (data : (reader p u).word l.found.base = n)
    (grant : WordRead p (put u .nextPC (fallPC base 118)) l.found.base)
    (write : OrdinaryWordWrite (put (raised base n u) .nextPC (fallPC base 120))
      l.found.base (p.physical l.found.base))
    (cont : Contiguous p l.found.base)
    (distinct : ∀ a b, DataByte l a → l.found.Contains b → p.physical a = p.physical b → a = b)
    (normal : ∀ a, l.found.Contains a → p.ordinary (p.physical a)) :
    let t := counted l p base n u
    BodyReplay base (link s) u (countTrace l base) t ∧
      Buffered d p base s t r 121 ∧ RowFrame l (reader p t) (reader p u) ∧
      lookupAt (reader p t) l.lookup = {lookupAt (reader p u) l.lookup with found := n+1#64} := by
  intro t
  obtain ⟨path,pc⟩ := count_run (resume.toCheckpoint.ready h loan) resume.pc resume.lookup
    grant data write (Layout.found_alignment v slot)
  obtain ⟨live,fixed,buffer⟩ := count_live (u := u) (base := base) v slot n cont normal
  simp only [scanFrame,Prod.mk.injEq] at fixed
  obtain ⟨sp,req,row,work,other⟩ := fixed
  obtain ⟨kept,same,updated⟩ := count_frame v slot resume.retained n cont distinct limit data
  have peer := same.peer v resume.peer
  exact ⟨path,⟨⟨resume.ok,same.resident v resume.ok resume.resident,kept,pc,
    ⟨resume.live.1.trans live.1,resume.live.2.trans live.2⟩,sp.trans resume.sp,peer.endpoint,
    work.trans resume.work,req.trans resume.request,row.trans resume.lookup,resume.spareReady.of_eq other⟩,
    buffer.trans resume.buffer,peer⟩,same,updated⟩

end Discv5.NodesRecord.RISCV64
