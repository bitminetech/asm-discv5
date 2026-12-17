import ImportedProofs.Discv5OnFindNode.ARM64Follow
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver l i d code initial}

theorem next_run (o : Start l i d code initial)
    (hit : ds[n]? = some dist) (w : Inv l i d code initial (.next ds n ys) s) (guard : Guard initial s)
    (read : s.mem.canRead (distances l n) 8 = true) :
    ∃ t, Replay initial.pc (continuation initial) s (localTrace initial l i (.next n)) t ∧
      Choosing l i d code initial (sitePC initial.pc (remoteNodeTarget (num dist))) ds (n+1) ys t ∧ Wanted l t dist ∧ dist ≤ 256 ∧ ys.length < 16 := by
  obtain ⟨h,room⟩ := w
  obtain ⟨lt,found⟩ := List.getElem?_eq_some_iff.mp hit
  have cell := h.cells n lt
  rw [found] at cell
  have loc : s.readReg64 (.gpr 28) + 13280#64 + (s.readReg64 (.gpr 27) <<< 3) = distances l n := by
    rw [h.work,h.baseReg]
    rfl
  have word : s.mem.read64 (distances l n) = num dist := cell
  obtain ⟨pathA,curA⟩ := nextDistance_run o.entry (h.toPinned.cursor o guard) loc word read
  have stepA := travel_nextDistance initial.pc (num dist) s
  have pinsA := stepA.pins h.toPinned curA.pc
  have guardA := Guard.follow guard stepA.mem
  have count : (nextDistanceState initial.pc (num dist) s).readReg64 (.gpr 27) = num (n+1) := by
    change s.readReg64 (.gpr 27) + 1 = _
    rw [h.baseReg,num_inc]
  have before := h.move pinsA (stepA.data) count rfl rfl
  have raw : (nextDistanceState initial.pc (num dist) s).readReg64 (.gpr 24) = num dist := rfl
  obtain ⟨path,cur⟩ := remoteNode_run o.entry (before.toPinned.cursor o guardA) raw
  have step := travel_remoteNode initial.pc (num dist) (nextDistanceState initial.pc (num dist) s)
  have pins := step.pins before.toPinned cur.pc
  exact ⟨_,pathA.append path,
    before.move pins (step.data) before.baseReg rfl rfl,
    raw,
    valid_value h.valid hit,room⟩

theorem zero_rule (o : Start l i d code initial)
    (zero : ds[n]? = some 0)
    (w : Inv l i d code initial (.next ds n ys) s) (guard : Guard initial s)
    (read : s.mem.canRead (distances l n) 8 = true) :
    Total (Step c) (Audit c) (.body (.next n)) s (Inv l i d code initial (.self ds (n+1) ys)) := by
  obtain ⟨t,path,next,_,_,room⟩ := next_run o zero w guard read
  exact local_step path (by intro a; cases a) ⟨next,room⟩

theorem positive_rule (o : Start l i d code initial)
    (hit : ds[n]? = some dist) (pos : dist ≠ 0)
    (w : Inv l i d code initial (.next ds n ys) s) (guard : Guard initial s)
    (read : s.mem.canRead (distances l n) 8 = true) :
    Total (Step c) (Audit c) (.body (.next n)) s (Inv l i d code initial (.remote ds (n+1) ys dist)) := by
  obtain ⟨t,path,next,wanted,small,room⟩ := next_run o hit w guard read
  have ne : num dist ≠ 0#64 := by
    intro eq
    apply pos
    have val := congrArg BitVec.toNat eq
    rw [num_nat (by omega)] at val
    exact val
  have pick : remoteNodeTarget (num dist) = 67 := by simp [remoteNodeTarget,ne]
  rw [pick] at next
  exact local_step path (by intro a; cases a) ⟨next,wanted,small,room⟩

end Discv5.OnFindNode.ARM64
