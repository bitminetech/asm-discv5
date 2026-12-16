import ImportedProofs.Discv5OnAddNode.DecoderLayout
import Proofs.Discv5NodesRecordCapacity

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (RecordAt extent apart opposite word_at)

structure DecoderRegions (l : Layout) : Prop where
  record : (extent l.record).Valid
  scratch : (extent l.decoder).Valid
  output : (extent l.output).Valid
  stack : (extent l.childStack).Valid
  room : l.target.decoderBytes ≤ l.childSP.toNat
  recordScratch : (extent l.record).Disjoint (extent l.decoder)
  recordOutput : (extent l.record).Disjoint (extent l.output)
  recordStack : (extent l.record).Disjoint (extent l.childStack)
  scratchOutput : (extent l.decoder).Disjoint (extent l.output)
  scratchStack : (extent l.decoder).Disjoint (extent l.childStack)
  outputStack : (extent l.output).Disjoint (extent l.childStack)

theorem decoder_regions {l : Layout} (v : l.Valid) : DecoderRegions l := by
  have stack := (Layout.stack_partition v).2.2.1
  have outRecord := (Layout.partition v).2.2.2.2.2.2.2.1
  have outScratch := (Layout.partition v).2.2.2.2.2.2.2.2.2.1
  have recScratch := Layout.record_decoder v
  have input := Layout.record_inside v
  have out := Layout.output_inside v
  have scratch := Layout.decoder_inside v
  refine ⟨input.1,scratch.1,out.1,stack.1,?_,apart recScratch,apart (opposite outRecord),
    apart (input.apart stack v.workspaceStack),apart (opposite outScratch),
    apart (scratch.apart stack v.workspaceStack),apart (out.apart stack v.workspaceStack)⟩
  have room := v.stackRoom
  unfold depth at room
  rw [Layout.child_sp v]
  omega

theorem byte_list {l : Layout} {desc : Descriptor l} {m : OnAddNode.Bytes} (v : l.Valid) (small : desc.wire.size ≤ 300)
    (raw : RecordAt (recordView l m) desc.wire) :
    Rlp.Layout.ByteListAt m (extent l.record) 24 desc.wire := by
  refine ⟨⟨⟨(decoder_regions v).record,(Layout.aligned v).2.2.1,by change 8 ≤ 328; decide,
    word_at (start := 0) (n := 328) raw.capacity (by decide)⟩,by decide,by decide,?_,
    word_at (start := 8) (n := 24) raw.offset (by decide),
    word_at raw.count (by omega)⟩,?_⟩
  · change 24 + 1*desc.wire.size ≤ 328
    omega
  · intro i
    have byte := raw.payload i.val (by rw [Array.length_toList]; exact i.isLt)
    rw [Array.getElem_toList] at byte
    exact byte

end Discv5.NodesRecord
