import ImportedProofs.Discv5OnFindNode.X86_64Follow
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

theorem duplicate_rule (o : Start l i d code initial)
    (same : ds[n]? = some v.toNat)
    (w : Inv l i d code initial (.compare j ds v n) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body (.compare n)) s (Inv l i d code initial (.inspect j ds)) := by
  obtain ⟨h,lt⟩ := w
  have cell := h.cells n lt
  have loc : s.regs.get .r15 + (13280 : Address) + (s.regs.get .rcx <<< 3) = distances l n := by
    change s.regs.r15 + 13280#64 + (s.regs.rcx <<< 3) = _
    rw [h.work,h.idx]
    rfl
  have word : s.mem.readSize .q (distances l n) = num ds[n] := by rw [byteView_read64]; exact cell
  obtain ⟨path,cur⟩ := duplicate_run o.entry (h.toPinned.cursor o guard) h.value loc word (o.valid _)
  have step := travel_duplicate initial.rip v (num ds[n]) s
  have pins := step.pins h.toPinned cur.pc
  have pick : duplicateNext v (num ds[n]) = 23 := by
    rw [List.getElem?_eq_getElem lt,Option.some.injEq] at same
    simp [duplicateNext,same,num]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact h.toParsing.move pins (step.data) h.ix rfl rfl rfl

theorem other_rule (o : Start l i d code initial)
    (diff : ds[n]? ≠ some v.toNat)
    (w : Inv l i d code initial (.compare j ds v n) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body (.compare n)) s (Inv l i d code initial (.advance j ds v n)) := by
  obtain ⟨h,lt⟩ := w
  have cell := h.cells n lt
  have loc : s.regs.get .r15 + (13280 : Address) + (s.regs.get .rcx <<< 3) = distances l n := by
    change s.regs.r15 + 13280#64 + (s.regs.rcx <<< 3) = _
    rw [h.work,h.idx]
    rfl
  have word : s.mem.readSize .q (distances l n) = num ds[n] := by rw [byteView_read64]; exact cell
  obtain ⟨path,cur⟩ := duplicate_run o.entry (h.toPinned.cursor o guard) h.value loc word (o.valid _)
  have step := travel_duplicate initial.rip v (num ds[n]) s
  have pins := step.pins h.toPinned cur.pc
  have pick : duplicateNext v (num ds[n]) = 42 := by
    have ne : num ds[n] ≠ v := by
      intro e
      apply diff
      have eq := congrArg BitVec.toNat e
      rw [num_nat (by have := h.valid.range ds[n] (List.getElem_mem lt); omega)] at eq
      rw [List.getElem?_eq_getElem lt,eq]
    simp [duplicateNext,Ne.symm ne]
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  refine ⟨h.toParsing.move pins (step.data) h.ix rfl rfl rfl,h.value,h.idx,h.room⟩

end Discv5.OnFindNode.X86_64
