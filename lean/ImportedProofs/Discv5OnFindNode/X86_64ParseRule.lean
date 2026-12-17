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

theorem bounds_regs (s : Cpu) (b w : Address) :
    let t := listBoundsState b w s
    let count := (s.regs.rax - s.regs.r14) >>> 5
    t.regs.rbx = count + 1 ∧ t.regs.rbp = w + count ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r12 = 0#64 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem parse_rule (o : Start l i d code initial)
    {xs : List Item} (ok : operands i.query = some xs)
    (w : Inv l i d code initial .parse s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .parse) s (Inv l i d code initial (.inspect (first i.query+1) [])) := by
  obtain ⟨h,kept,arg⟩ := w
  have data := (o.before.keep kept).decoded
  have index := field_index l data.valid (operands_iff.mp ok)
  have extent : (byteView s.mem).read64 (field l i.query+24#64) = (num (1+childrenRecords xs)) := by
    rw [field_hit l (operands_iff.mp ok)]
    exact data.span xs ok
  have whereAt : (s.regs.r15+23776#64)+8#64 = header l+8#64 := by rw [h.work]; rfl
  have headerWord : s.mem.readSize .q (header l+8#64) = i.query.offset := by
    rw [byteView_read64]
    exact data.offset
  obtain ⟨pathA,curA⟩ := listOrigin_run o.entry (h.cursor o guard) whereAt headerWord
  have stepA := travel_listOrigin initial.rip i.query.offset s
  have pinsA := stepA.pins h curA.pc
  have guardA := Guard.follow guard stepA.mem
  have target : (listOriginState initial.rip i.query.offset s).regs.rax = field l i.query := arg
  have baseAddr : (listOriginState initial.rip i.query.offset s).regs.r14 = origin l i.query := by
    change (s.regs.r15+23776#64)+i.query.offset = _
    rw [h.work]; rfl
  have spanAt : (listOriginState initial.rip i.query.offset s).regs.rax + 24#64 = field l i.query+24#64 := by rw [target]
  have spanWord : (listOriginState initial.rip i.query.offset s).mem.readSize .q (field l i.query+24#64) = (num (1+childrenRecords xs)) := by
    rw [byteView_read64,(stepA.data)]
    exact extent
  obtain ⟨path,cur⟩ := listBounds_run o.entry (pinsA.cursor o guardA) spanAt spanWord
  have step := travel_listBounds initial.rip (num (1+childrenRecords xs)) (listOriginState initial.rip i.query.offset s)
  have pins := step.pins pinsA cur.pc
  apply local_step (pathA.append path) (by intro a; cases a)
  refine ⟨pins,?_,⟨by decide,by simp,by simp⟩,empty _ _ _,?_,?_,?_,?_⟩
  · rw [(step.data),(stepA.data)]
    exact kept
  · rw [(bounds_regs _ _ _).1,target,baseAddr,index,num_inc]
  · rw [(bounds_regs _ _ _).2.1,target,baseAddr,index,BitVec.add_comm,end_index ok]
  · exact (bounds_regs _ _ _).2.2.1.trans baseAddr
  · exact (bounds_regs _ _ _).2.2.2

end Discv5.OnFindNode.X86_64
