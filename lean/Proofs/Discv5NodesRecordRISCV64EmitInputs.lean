import Proofs.Discv5NodesRecordEmitLoan
import Proofs.Discv5NodesRecordRISCV64FindAccess
import Proofs.Discv5NodesRecordRISCV64EmitFrame

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.OnAddNode (RecordAt word64)
open Discv5.OnAddNode.RISCV64 (reader atBase load64)
open Discv5.EmitFound.RISCV64
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

variable {l : Layout} {p : Placement} {s : Machine} {wire : ByteArray} {r : ENRDecode.CheckedRecord}

open Discv5.OnAddNode (Inside)

theorem emit_inputs (v : l.Valid) (work : Action.RISCV64.argScratch s = l.workspace.base)
    (small : wire.size ≤ 300) (encoded : r.record.encode = .ok wire)
    (record : RecordAt (recordView l (view p s).byteAt) wire) :
    24 ≤ (cachedOffset p s).toNat ∧ (cachedOffset p s).toNat + cachedLength p s ≤ 328 ∧
    cachedLength p s ≤ EthLib.Networking.Enr.MAX_RECORD_SIZE ∧
    Inside (headerLoan s) l.workspace ∧ Inside (recordLoan p s) l.workspace ∧
    Inside (targetRegion s) l.workspace ∧ Inside (Action.RISCV64.scratchLoan s) l.workspace := by
  obtain ⟨_,off,len⟩ := emit_cache (r := r) (l := l) (p := p) (s := s) work small encoded record
  have addr : byteList s = l.record.base := by rw [byteList,work]; rfl
  rw [off,len]
  refine ⟨by decide,?_,small,?_,?_,?_,?_⟩
  · change 24 + wire.size ≤ 328
    omega
  · rw [headerLoan,offsetField,addr]
    exact Layout.emit_header v
  · rw [recordLoan,addr,off,len]
    exact (Layout.record_data v small).trans (Layout.record_inside v)
  · rw [targetRegion,targetPointer,work]
    exact (Layout.decoded_span v).trans (Layout.output_inside v)
  · rw [Action.RISCV64.scratchLoan,Action.RISCV64.scratchField,work]
    exact Layout.queue_ptr v

theorem emit_readonly (v : l.Valid) (work : Action.RISCV64.argScratch s = l.workspace.base)
    (small : wire.size ≤ 300) (encoded : r.record.encode = .ok wire)
    (record : RecordAt (recordView l (view p s).byteAt) wire)
    {a : Address} (hit : EmitFound.RISCV64.ReadOnly p s a) : l.workspace.Contains a := by
  obtain ⟨_,_,_,head,data,id,queue⟩ := emit_inputs (r := r) (s := s) (p := p) v work small encoded record
  exact hit.elim (queue.2 a) (fun h => h.elim (id.2 a) (fun z => z.elim (head.2 a) (data.2 a)))

end Discv5.NodesRecord.RISCV64
