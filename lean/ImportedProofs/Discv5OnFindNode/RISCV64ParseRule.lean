import ImportedProofs.Discv5OnFindNode.RISCV64Follow
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

theorem parse_rule (o : Start p base l i d code initial)
    {xs : List Item} (ok : operands i.query = some xs)
    (w : Inv p base l i d code initial .parse s) (guard : Guard p base initial s)
    (headerRead : ∀ u, Kept s u → u.mem = s.mem → WordRead p u (header l+8#64))
    (spanRead : ∀ u, Kept (listOriginState base l.scratch.base i.query.offset s) u → u.mem = (listOriginState base l.scratch.base i.query.offset s).mem → WordRead p u (field l i.query+24#64)) :
    Total (Step c) (Audit c) (.body .parse) s (Inv p base l i d code initial (.inspect (first i.query+1) [])) := by
  obtain ⟨h,kept,arg⟩ := w
  have data := (o.before.keep kept).decoded
  have index := field_index l data.valid (operands_iff.mp ok)
  have extent : (ramView p s).read64 (field l i.query+24#64) = (num (1+childrenRecords xs)) := by
    rw [field_hit l (operands_iff.mp ok)]
    exact data.span xs ok
  have headerWord : mappedBytes (view p s) (header l+8#64) 8 = i.query.offset := by
    rw [← view_word]
    exact data.offset
  obtain ⟨pathA,keptA⟩ := listOrigin_run guard h.pc h.work headerRead headerWord
  have stepA := travel_listOrigin base l.scratch.base i.query.offset s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have target : (listOriginState base l.scratch.base i.query.offset s).regs.get? .x9 = some (field l i.query) := (by simp (disch := decide) only [listOriginState,advance_other]; exact arg)
  have baseAddr : (listOriginState base l.scratch.base i.query.offset s).regs.get? .x25 = some (origin l i.query) := by
    simp (disch := decide) only [listOriginState,advance_here]
    rfl
  have spanWord : mappedBytes (view p (listOriginState base l.scratch.base i.query.offset s)) (field l i.query+24#64) 8 = (num (1+childrenRecords xs)) := by
    rw [← view_word,(stepA.data p)]
    exact extent
  obtain ⟨path,_⟩ := listBounds_run guardA pinsA.pc target baseAddr spanRead spanWord
  have step := travel_listBounds base (field l i.query) (origin l i.query) (num (1+childrenRecords xs)) (listOriginState base l.scratch.base i.query.offset s)
  have pins := step.pins pinsA (advance_pc _ _ _ _)
  apply local_step (pathA.append path) (by intro a; cases a)
  refine ⟨pins,?_,⟨by decide,by simp,by simp⟩,empty _ _ _,?_,?_,?_,?_⟩
  · rw [(step.data p),(stepA.data p)]
    exact kept
  · simp (disch := decide) only [listBoundsState,advance_other,advance_here,index,num_inc]
  · simp (disch := decide) only [listBoundsState,advance_other,advance_here,index]
    rw [BitVec.add_comm,end_index ok]
  · simp (disch := decide) only [listBoundsState,advance_other]
    exact baseAddr
  · unfold listBoundsState
    exact advance_here _ _ _ _ (by decide)

end Discv5.OnFindNode.RISCV64
