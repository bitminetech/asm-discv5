import Proofs.Discv5NodesRecordStore

namespace Discv5.NodesRecord

open Discv5.Baseline
open Discv5.OnAddNode (window window_base Inside opposite word64 observeBytes RecordAt)

variable {l : Layout}

def Descriptor.wire (d : Descriptor l) := d.view.header ++ d.view.payload
def Descriptor.inputSpan (d : Descriptor l) := window l.message.base (d.payload-prefixWidth d.length) d.wire.size
def Descriptor.recordData (d : Descriptor l) := window l.record.base 24 d.wire.size
def Descriptor.lengthWord (d : Descriptor l) := BitVec.ofNat 64 d.wire.size

theorem Descriptor.total_word (d : Descriptor l) (v : l.Valid) : total d.length = d.lengthWord := by
  rw [lengthWord,wire,← d.size v,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Descriptor.source_count (d : Descriptor l) (v : l.Valid) :
    (BitVec.ofNat 64 d.wire.size).toNat = d.wire.size := by
  change d.lengthWord.toNat = _
  rw [← d.total_word v]
  exact d.size v

theorem Descriptor.input_payload (d : Descriptor l) (v : l.Valid) : Inside d.inputSpan l.message := by
  rw [inputSpan,wire,d.view.size]
  exact d.located.grant v

theorem Descriptor.source_addr (d : Descriptor l) (v : l.Valid) :
    BitVec.ofNat 64 d.payload + 9408#64 + l.workspace.base - BitVec.ofNat 64 (prefixWidth d.length) =
      d.inputSpan.base := by
  apply Eq.trans _ (d.located.address v)
  change _ = l.workspace.base + 9408#64 + BitVec.ofNat 64 d.payload - _
  rw [BitVec.add_comm _ l.workspace.base, BitVec.add_comm (BitVec.ofNat 64 d.payload) 9408#64,
    ← BitVec.add_assoc]

theorem Descriptor.input_fit (d : Descriptor l) :
    d.payload - prefixWidth d.length + d.wire.size ≤ l.message.size := by
  have low := d.located.headerRoom
  rw [prefix_exact d.length d.view.headerEq] at low
  have high := d.located.range
  rw [wire,d.view.size]
  change _ ≤ l.messageSize
  omega

theorem Descriptor.record_payload (d : Descriptor l) (v : l.Valid) (small : d.wire.size ≤ 300) :
    Inside d.recordData l.record := Layout.record_data v small

theorem Descriptor.record_data_inside (d : Descriptor l) (v : l.Valid) (small : d.wire.size ≤ 300) :
    Inside d.recordData l.workspace := (d.record_payload v small).trans (Layout.record_inside v)

theorem Layout.message_record (v : l.Valid) : l.message.Disjoint l.record :=
  (partition v).2.2.2.2.2.2.2.2.2.2.2.1

theorem Layout.record_items (v : l.Valid) : l.record.Disjoint l.items :=
  (partition v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Layout.record_stack (v : l.Valid) : l.record.Disjoint l.stack :=
  fun a inside => v.workspaceStack a ((record_inside v).2 a inside)

theorem Layout.savedSP (l : Layout) : l.saved.base - BitVec.ofNat 64 l.target.linkBytes = l.childSP := by
  change l.sp - BitVec.ofNat 64 (frameBytes l.target) - _ = _
  rw [Layout.childSP,BitVec.ofNat_add,BitVec.sub_sub]

theorem Descriptor.copy_separate (d : Descriptor l) (v : l.Valid) (small : d.wire.size ≤ 300) :
    d.inputSpan.Disjoint d.recordData :=
  (d.input_payload v).apart (d.record_payload v small) (Layout.message_record v)

def WireBytes (d : Descriptor l) (m : OnAddNode.Bytes) : Prop :=
  observeBytes m d.inputSpan.base d.wire.size = d.wire.data.toList.map UInt8.toBitVec

variable {d : Descriptor l} {m n : OnAddNode.Bytes}

theorem WireBytes.preserve (h : WireBytes d m) (v : l.Valid)
    (same : ∀ a, l.message.Contains a → n a = m a) : WireBytes d n := by
  apply Eq.trans _ h
  apply List.map_congr_left
  intro i hi
  apply same
  apply (d.input_payload v).2
  have bound : i < d.inputSpan.size := List.mem_range.mp hi
  rw [Region.Contains,window_base (d.input_payload v).1 bound]
  omega

theorem record_offset (d : Descriptor l) : d.recordData.base = l.record.base + 24#64 := rfl

theorem header_in_record (d : Descriptor l) (v : l.Valid) {i : Nat} (fit : i < 24) :
    l.record.Contains (l.record.base + BitVec.ofNat 64 i) ∧
    ¬d.recordData.Contains (l.record.base + BitVec.ofNat 64 i) := by
  have valid := (Layout.record_inside v).1
  have width : l.record.size = 328 := rfl
  have base := window_base valid (off := 24) (by omega)
  have addr := window_base valid (off := i) (by omega)
  unfold Region.Contains
  rw [record_offset, addr]
  change (l.record.base + 24#64).toNat = _ at base
  omega

theorem header_frame (v : l.Valid) (initial : Header l m d.lengthWord)
    (frame : ∀ a, l.record.Contains a → ¬d.recordData.Contains a → n a = m a) :
    Header l n d.lengthWord := by
  have eq (i : Nat) (fit : i < 24) : recordView l n i = recordView l m i :=
    frame _ (header_in_record d v fit).1 (header_in_record d v fit).2
  have word (i : Nat) (fit : i+8 ≤ 24) : word64 (recordView l n) i = word64 (recordView l m) i := by
    unfold word64
    rw [eq _ (by omega), eq _ (by omega), eq _ (by omega), eq _ (by omega), eq _ (by omega),
      eq _ (by omega), eq _ (by omega), eq _ (by omega)]
  rw [Header, word 0 (by decide), word 8 (by decide), word 16 (by decide)]
  exact initial

theorem Header.preserve {size : Address} (h : Header l m size) (v : l.Valid)
    (same : ∀ a, l.record.Contains a → n a = m a) : Header l n size := by
  have eq (i : Nat) (fit : i < 24) : recordView l n i = recordView l m i :=
    same _ (record_byte v fit)
  have word (i : Nat) (fit : i + 8 ≤ 24) : word64 (recordView l n) i = word64 (recordView l m) i := by
    unfold word64
    rw [eq _ (by omega),eq _ (by omega),eq _ (by omega),eq _ (by omega),
      eq _ (by omega),eq _ (by omega),eq _ (by omega),eq _ (by omega)]
  unfold Header
  rw [word 0 (by decide),word 8 (by decide),word 16 (by decide)]
  exact h

theorem Layout.item_offset {i : Nat} (v : l.Valid) (hi : i < 8) :
    l.workspace.Contains (l.item.base + 8#64 + BitVec.ofNat 64 i) ∧
    ¬l.record.Contains (l.item.base + 8#64 + BitVec.ofNat 64 i) := by
  have hit := (item_inside v).2 _ ((item_word v (offset := 8) (by decide)).2 i hi)
  exact ⟨(items_inside v).2 _ hit, fun atRecord => record_items v _ atRecord hit⟩

theorem record_after_copy (v : l.Valid) (header : Header l m d.lengthWord) (event : WireBytes d m)
    (frame : ∀ a, l.record.Contains a → ¬d.recordData.Contains a → n a = m a)
    (copy : observeBytes n d.recordData.base d.wire.size =
      observeBytes m d.inputSpan.base d.wire.size) :
    RecordAt (recordView l n) d.wire := by
  obtain ⟨cap, off, count⟩ := header_frame v header frame
  refine ⟨cap, off, count, ?_⟩
  have payload := OnAddNode.Slice.fromList (copy.trans event)
  intro i hi
  have b := payload i hi
  rw [Nat.zero_add, record_offset] at b
  simpa only [recordView, BitVec.ofNat_add, BitVec.add_assoc] using b

end Discv5.NodesRecord
