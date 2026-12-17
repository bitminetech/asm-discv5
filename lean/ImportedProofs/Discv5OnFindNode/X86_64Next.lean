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

theorem next_run (o : Start l i d code initial)
    (hit : ds[n]? = some dist) (w : Inv l i d code initial (.next ds n ys) s) (guard : Guard initial s) :
    ∃ t, Replay initial.rip (continuation initial) s (localTrace initial l i (.next n)) t ∧
      Choosing l i d code initial (sitePC initial.rip (remoteNodeTarget (num dist))) ds (n+1) ys t ∧ Wanted l t dist ∧ dist ≤ 256 ∧ ys.length < 16 := by
  obtain ⟨h,room⟩ := w
  obtain ⟨lt,found⟩ := List.getElem?_eq_some_iff.mp hit
  have cell := h.cells n lt
  rw [found] at cell
  have loc : s.regs.r15 + 13280#64 + (s.regs.r14 <<< 3) = distances l n := by
    rw [h.work,h.baseReg]
    rfl
  have word : s.mem.readSize .q (distances l n) = num dist := by rw [byteView_read64]; exact cell
  obtain ⟨pathA,curA⟩ := nextDistance_run o.entry (h.toPinned.cursor o guard) loc word
  have stepA := travel_nextDistance initial.rip (num dist) s
  have pinsA := stepA.pins h.toPinned curA.pc
  obtain ⟨spillRun,spilled,same,saved⟩ := stash o pinsA (num dist) rfl
  have all := (show Unchanged l (byteView s.mem) (byteView (nextDistanceState initial.rip (num dist) s).mem) from by rw [stepA.data]; exact fun _ _ => rfl).trans same
  have scratch := unchanged_scratch all o.before.valid
  have before : Choosing l i d code initial (sitePC initial.rip 56) ds (n+1) ys (stashDistanceState initial.rip (top l) (num dist) (nextDistanceState initial.rip (num dist) s)) := by
    refine ⟨spilled,h.kept.trans (unchanged_preserved all),h.valid,
      Distances.keep o.before.valid h.valid.size h.cells scratch,
      Choices.keep o.before.valid h.bound h.picks scratch,h.bound,h.nDist,h.outCount,?_⟩
    change s.regs.r14 + 1 = _
    rw [h.baseReg,num_inc]
  have raw : (stashDistanceState initial.rip (top l) (num dist) (nextDistanceState initial.rip (num dist) s)).regs.rax = num dist := rfl
  obtain ⟨path,cur⟩ := remoteNode_run o.entry (before.toPinned.cursor o trivial) raw (o.valid _)
  have step := travel_remoteNode initial.rip (num dist) (stashDistanceState initial.rip (top l) (num dist) (nextDistanceState initial.rip (num dist) s))
  have pins := step.pins before.toPinned cur.pc
  exact ⟨_,(pathA.append spillRun).append path,
    before.move pins (step.data) before.baseReg rfl rfl,
    saved,
    valid_value h.valid hit,room⟩

theorem zero_rule (o : Start l i d code initial)
    (zero : ds[n]? = some 0)
    (w : Inv l i d code initial (.next ds n ys) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body (.next n)) s (Inv l i d code initial (.self ds (n+1) ys)) := by
  obtain ⟨t,path,next,_,_,room⟩ := next_run o zero w guard
  exact local_step path (by intro a; cases a) ⟨next,room⟩

theorem positive_rule (o : Start l i d code initial)
    (hit : ds[n]? = some dist) (pos : dist ≠ 0)
    (w : Inv l i d code initial (.next ds n ys) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body (.next n)) s (Inv l i d code initial (.remote ds (n+1) ys dist)) := by
  obtain ⟨t,path,next,wanted,small,room⟩ := next_run o hit w guard
  have ne : num dist ≠ 0#64 := by
    intro eq
    apply pos
    have val := congrArg BitVec.toNat eq
    rw [num_nat (by omega)] at val
    exact val
  have pick : remoteNodeTarget (num dist) = 61 := by simp [remoteNodeTarget,ne]
  rw [pick] at next
  exact local_step path (by intro a; cases a) ⟨next,wanted,small,room⟩

end Discv5.OnFindNode.X86_64
