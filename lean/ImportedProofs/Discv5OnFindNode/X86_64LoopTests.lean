import ImportedProofs.Discv5OnFindNode.X86_64Move
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}
variable {auth : MsgFinish.X86_64.Authority}

variable {c : Driver l i d code initial}

theorem more_rule (o : Start l i d code initial)
    (child : OnFindNode.Child i.query j z) (lt : j < limit i.query)
    (w : Inv l i d code initial (.inspect j ds) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .inspect) s (Inv l i d code initial (.item j ds z)) := by
  change Parsing l i d code initial (sitePC initial.rip 23) j ds s at w
  have h := w
  obtain ⟨path,cursor⟩ := items_run o.entry (h.toPinned.cursor o guard) h.ix h.limitReg (o.valid _)
  have step := travel_items initial.rip (num j) (num (limit i.query)) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : itemsNext (num j) (num (limit i.query)) = 25 := by
    have lim := Nat.le_trans (child_bounds child).2.2 o.before.decoded.valid.1
    simp [itemsNext,num_nat lim,num_nat (Nat.le_trans (Nat.le_of_lt lt) lim),lt]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data) h.ix rfl rfl rfl, child⟩

theorem collected_rule (o : Start l i d code initial)
    (_ok : accepted i.query = some ds)
    (w : Inv l i d code initial (.inspect (limit i.query) ds) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .inspect) s (Inv l i d code initial (.beginSelect ds)) := by
  change Parsing l i d code initial (sitePC initial.rip 23) (limit i.query) ds s at w
  have h := w
  obtain ⟨path,cursor⟩ := items_run o.entry (h.toPinned.cursor o guard) h.ix h.limitReg (o.valid _)
  have step := travel_items initial.rip (num (limit i.query)) (num (limit i.query)) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : itemsNext (num (limit i.query)) (num (limit i.query)) = 47 := by
    simp [itemsNext]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.move pins (step.data) h.ix rfl rfl rfl

theorem probe_rule (o : Start l i d code initial)
    (lt : n < ds.length)
    (w : Inv l i d code initial (.probe j ds v n) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body (.probe n)) s (Inv l i d code initial (.compare j ds v n)) := by
  change Probing l i d code initial (sitePC initial.rip 38) j ds v n s at w
  have h := w
  obtain ⟨path,cursor⟩ := duplicateEnd_run o.entry (h.toPinned.cursor o guard) h.idx h.nDist (o.valid _)
  have step := travel_duplicateEnd initial.rip (num n) (num ds.length) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : duplicateEndNext (num n) (num ds.length) = 40 := by
    have lim : ds.length ≤ 1280 := Nat.le_trans h.valid.size (by decide)
    simp [duplicateEndNext,num_nat lim,num_nat (Nat.le_trans (Nat.le_of_lt lt) lim),lt]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨⟨h.toParsing.move pins (step.data) h.ix rfl rfl rfl,h.value,h.idx,h.room⟩, lt⟩

theorem endProbe_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.probe j ds v ds.length) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body (.probe ds.length)) s (Inv l i d code initial (.insert j ds v)) := by
  change Probing l i d code initial (sitePC initial.rip 38) j ds v ds.length s at w
  have h := w
  obtain ⟨path,cursor⟩ := duplicateEnd_run o.entry (h.toPinned.cursor o guard) h.idx h.nDist (o.valid _)
  have step := travel_duplicateEnd initial.rip (num ds.length) (num ds.length) s
  have pins := step.pins h.toPinned cursor.pc
  have pick : duplicateEndNext (num ds.length) (num ds.length) = 44 := by
    simp [duplicateEndNext]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨h.toParsing.move pins (step.data) h.ix rfl rfl rfl,h.value,h.idx,h.room⟩

end Discv5.OnFindNode.X86_64
