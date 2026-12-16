import Proofs.Discv5NodesRecordEmitLoan
import Proofs.Discv5NodesRecordX86_64FindAccess
import Proofs.Discv5NodesRecordX86_64EmitFrame

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.OnAddNode (RecordAt word64)
open Discv5.OnAddNode.X86_64 (reader atBase load64)
open Discv5.EmitFound.X86_64
open X86

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

variable {l : Layout} {s : Cpu} {wire : ByteArray} {r : ENRDecode.CheckedRecord}

open Discv5.OnAddNode (Inside)

theorem emit_inputs (v : l.Valid) (work : s.regs.rdi = l.workspace.base)
    (small : wire.size ≤ 300) (encoded : r.record.encode = .ok wire)
    (record : RecordAt (recordView l s.mem.read) wire) :
    24 ≤ (cachedOffset s).toNat ∧ (cachedOffset s).toNat + cachedLength s ≤ 328 ∧
    cachedLength s ≤ EthLib.Networking.Enr.MAX_RECORD_SIZE ∧
    Inside (headerLoan s) l.workspace ∧ Inside (input s) l.workspace ∧
    Inside (idLoan s) l.workspace ∧ Inside (Action.X86_64.scratchLoan s) l.workspace := by
  obtain ⟨_,off,len⟩ := emit_cache (r := r) (l := l) (s := s) work small encoded record
  have addr : byteList s = l.record.base := by rw [byteList,work]; rfl
  rw [off,len]
  refine ⟨by decide,?_,small,?_,?_,?_,?_⟩
  · change 24 + wire.size ≤ 328
    omega
  · rw [headerLoan,offsetField,addr]
    exact Layout.emit_header v
  · rw [input,addr,off,len]
    exact (Layout.record_data v small).trans (Layout.record_inside v)
  · rw [idLoan,work]
    exact (Layout.decoded_span v).trans (Layout.output_inside v)
  · rw [Action.X86_64.scratchLoan,Action.X86_64.scratchField,work]
    exact Layout.queue_ptr v

theorem emit_separate (v : l.Valid) (work : s.regs.rdi = l.workspace.base)
    (small : wire.size ≤ 300) (encoded : r.record.encode = .ok wire)
    (record : RecordAt (recordView l s.mem.read) wire)
    (ret : returnSlot s = l.link)
    (code : ∀ t ∈ imageRegions s, t.Disjoint l.childStack ∧ t.Disjoint l.actions)
    {t : Region} (hit : t ∈ readRegions s) : t.Disjoint l.childStack ∧ t.Disjoint l.actions := by
  obtain ⟨_,_,_,head,data,id,queue⟩ := emit_inputs (r := r) (s := s) v work small encoded record
  simp only [readRegions,List.mem_cons] at hit
  apply Layout.emit_stable v
  rcases hit with rfl|rfl|rfl|rfl|rfl|text
  · exact .inl head
  · exact .inl data
  · exact .inl id
  · exact .inr (.inl ret)
  · exact .inl queue
  · exact .inr (.inr (code _ text))

end Discv5.NodesRecord.X86_64
