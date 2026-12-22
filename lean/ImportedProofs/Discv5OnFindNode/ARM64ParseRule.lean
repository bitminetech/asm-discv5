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

theorem parse_rule (o : Start l i d code initial)
    {xs : List Item} (ok : operands i.query = some xs)
    (w : Inv l i d code initial .parse s) (guard : Guard initial s)
    (headerRead : s.mem.canRead (header l+8#64) 8 = true)
    (spanRead : (listOriginState initial.pc i.query.offset s).mem.canRead (field l i.query+24#64) 8 = true) :
    Total (Step c) (Audit c) (.body .parse) s (Inv l i d code initial (.inspect (first i.query+1) [])) := by
  obtain ⟨h,kept,arg⟩ := w
  have data := (o.before.keep kept).decoded
  have index := field_index l data.valid (operands_iff.mp ok)
  have extent : s.mem.read64 (field l i.query+24#64) = (num (1+childrenRecords xs)) := by
    rw [field_hit l (operands_iff.mp ok)]
    exact data.span xs ok
  have whereAt : (s.readReg64 (.gpr 28)+23776#64)+8#64 = header l+8#64 := by rw [h.work]; rfl
  have headerWord : s.mem.read64 (header l+8#64) = i.query.offset := by
    exact data.offset
  obtain ⟨pathA,curA⟩ := listOrigin_run o.entry (h.cursor o guard) whereAt headerWord headerRead
  have stepA := travel_listOrigin initial.pc i.query.offset s
  have pinsA := stepA.pins h curA.pc
  have guardA := Guard.follow guard stepA.mem
  have target : (listOriginState initial.pc i.query.offset s).readReg64 (.gpr 19) = field l i.query := arg
  have baseAddr : (listOriginState initial.pc i.query.offset s).readReg64 (.gpr 27) = origin l i.query := by
    change (s.readReg64 (.gpr 28)+23776#64) + i.query.offset = _
    rw [h.work]; rfl
  have spanAt : (listOriginState initial.pc i.query.offset s).readReg64 (.gpr 19) + 24#64 = field l i.query+24#64 := by rw [target]
  have spanWord : (listOriginState initial.pc i.query.offset s).mem.read64 (field l i.query+24#64) = (num (1+childrenRecords xs)) := by
    rw [(stepA.data)]
    exact extent
  obtain ⟨path,cur⟩ := listBounds_run o.entry (pinsA.cursor o guardA) spanAt spanWord spanRead
  have step := travel_listBounds initial.pc (num (1+childrenRecords xs)) (listOriginState initial.pc i.query.offset s)
  have pins := step.pins pinsA cur.pc
  apply local_step (pathA.append path) (by intro a; cases a)
  refine ⟨pins,?_,⟨by decide,by simp,by simp⟩,empty _ _ _,?_,?_,?_,?_⟩
  · rw [(step.data),(stepA.data)]
    exact kept
  · change (((listOriginState initial.pc i.query.offset s).readReg64 (.gpr 19) - (listOriginState initial.pc i.query.offset s).readReg64 (.gpr 27)) >>> 5) + 1 = _
    rw [target,baseAddr,index,num_inc]
  · change (((listOriginState initial.pc i.query.offset s).readReg64 (.gpr 19) - (listOriginState initial.pc i.query.offset s).readReg64 (.gpr 27)) >>> 5) + (num (1+childrenRecords xs)) = _
    rw [target,baseAddr,index,end_index ok]
  · exact baseAddr
  · rfl

end Discv5.OnFindNode.ARM64
