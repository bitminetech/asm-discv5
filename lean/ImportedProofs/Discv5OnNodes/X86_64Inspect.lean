import ImportedProofs.Discv5OnNodes.X86_64List

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

theorem inspect_rule (o : Start l i d code initial)
    (hit : OnNodes.Child i.query j x)
    (w : Inv l i d code initial (.inspect j) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .inspect) s (Inv l i d code initial (.advance j x)) := by
  have h := w.1
  have row := w.2.2
  obtain ⟨path,cursor⟩ := items_run o.entry (h.cursor o guard) row.index row.limit (o.valid _)
  have step := travel_items initial.rip (num j) (num (stop i.query)) s
  have pins := step.pins h cursor.pc
  have strict := (inspect_lt o.before.decoded.valid (accepted w.2.1.choose_spec.1.selected).2.2.1 hit.bounds.1.le).mpr hit.bounds.1
  have pick : itemsNext (num j) (num (stop i.query)) = 57 := by
    simp [itemsNext]; exact strict
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,w.2.1,⟨row.request,
      row.index,
      row.limit,
      row.origin,
      row.lookup,
      row.count⟩⟩

theorem finished_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.inspect (stop i.query)) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .inspect) s (Inv l i d code initial .known) := by
  have h := w.1
  have row := w.2.2
  obtain ⟨path,cursor⟩ := items_run o.entry (h.cursor o guard) row.index row.limit (o.valid _)
  have step := travel_items initial.rip (num (stop i.query)) (num (stop i.query)) s
  have pins := step.pins h cursor.pc
  have pick : itemsNext (num (stop i.query)) (num (stop i.query)) = 66 := by
    simp [itemsNext]
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,w.2.1,row.request,row.count⟩

theorem again_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.again j) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .again) s (Inv l i d code initial (.inspect j)) := by
  have h := w.1
  have row := w.2.2
  obtain ⟨path,cursor⟩ := repeatChild_run o.entry (h.cursor o guard) (o.valid _)
  have step := travel_repeatChild initial.rip s
  have pins := step.pins h cursor.pc
  apply local_step path (by intro e; cases e)
  exact ⟨pins,w.2.1,⟨row.request,
      row.index,
      row.limit,
      row.origin,
      row.lookup,
      row.count⟩⟩

end Discv5.OnNodes.X86_64
