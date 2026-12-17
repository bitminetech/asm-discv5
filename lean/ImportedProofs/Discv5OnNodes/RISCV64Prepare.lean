import ImportedProofs.Discv5OnNodes.RISCV64Begin

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

open Reference.MsgField (childrenRecords)

theorem prepare_rule (o : Start p base l i d code initial)
    (rows : InputRows l i p initial)
    (w : Inv p base l i d code initial .prepare s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (OnPong.header l+8#64))
    (readCount : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (field l i.query 2+24#64)) :
    Total (Step c) (Audit c) (.body .prepare) s (Inv p base l i d code initial (.inspect (start i.query))) := by
  obtain ⟨h,clean,sel,count,root,req,lookup⟩ := w
  have scan := begin_scan o sel rows clean
  have dec := (o.before.keep clean).decoded
  let xs := (entries i.query).getD []
  have hit : entries i.query = some xs := (accepted sel).2.2.1
  have index := field_index l dec.valid hit
  have offset := dec.offset
  have span : (ramView p s).read64 (field l i.query 2+24#64) = num (1+childrenRecords xs) := span_eq dec hit
  rw [view_word] at offset span
  let a := makeHeaderState base l.scratch.base s
  let b := readOffsetState base i.query.offset a
  let u := originState base (OnPong.header l) i.query.offset (field l i.query 2) b
  let v := readSpanState base (num (1 + childrenRecords xs)) u
  obtain ⟨pa,ka⟩ := makeHeader_run guard h.pc h.work
  have ta := travel_makeHeader base l.scratch.base s
  have ha := ta.pins h (advance_pc _ _ _ _)
  have head : a.regs.get? .x20 = some (OnPong.header l) := by
    unfold a makeHeaderState
    exact advance_here _ _ _ _ (by decide)
  obtain ⟨pb,kb⟩ := readOffset_run (guard.follow ka ta.mem) ha.pc head
    (fun t k m => read t (ka.trans k) (m.trans ta.mem)) offset
  have tb := ta.trans (travel_readOffset base i.query.offset a)
  have hb := tb.pins h (advance_pc _ _ _ _)
  have ptr : b.regs.get? .x20 = some (OnPong.header l) := by
    rw [show b = readOffsetState base i.query.offset a from rfl,readOffsetState,
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact head
  have rel : b.regs.get? .x5 = some i.query.offset := by
    unfold b readOffsetState
    exact advance_here _ _ _ _ (by decide)
  have item : b.regs.get? .x22 = some (field l i.query 2) := by
    simp (disch := decide) only [b,a,makeHeaderState,readOffsetState,advanceData,read_put_other]
    exact root
  obtain ⟨pu,ku⟩ := origin_run (guard.follow (ka.trans kb) tb.mem) hb.pc ptr rel item
  have tu := tb.trans (travel_origin base (OnPong.header l) i.query.offset (field l i.query 2) b)
  have hu := tu.pins h (advance_pc _ _ _ _)
  have child : u.regs.get? .x22 = some (field l i.query 2) := by
    simp (disch := decide) only [u,originState,advanceData,read_put_other]
    exact item
  have kept := (ka.trans kb).trans ku
  obtain ⟨pv,kv⟩ := readSpan_run (guard.follow kept tu.mem) hu.pc child
    (fun t k m => readCount t (kept.trans k) (m.trans tu.mem)) span
  have tv := tu.trans (travel_readSpan base (num (1+childrenRecords xs)) u)
  have hv := tv.pins h (advance_pc _ _ _ _)
  have size : v.regs.get? .x19 = some (num (1+childrenRecords xs)) := by
    unfold v readSpanState
    exact advance_here _ _ _ _ (by decide)
  have idx : v.regs.get? .x18 = some (num (OnPong.first i.query 2)) := by
    simp (disch := decide) only [v,u,readSpanState,originState,advanceData,read_put_other,read_put]
    exact congrArg some index
  obtain ⟨pend,_⟩ := getLimit_run (guard.follow (kept.trans kv) tv.mem) hv.pc size idx
  have step := tv.trans (travel_getLimit base (num (1+childrenRecords xs)) (num (OnPong.first i.query 2)) v)
  have pins := step.pins h (advance_pc _ _ _ _)
  apply local_step ((((pa.append pb).append pu).append pv).append pend) (by intro e; cases e)
  refine ⟨pins,scan,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · simp (disch := decide) only [getLimitState,makeHeaderState,readOffsetState,
      originState,readSpanState,advanceData,read_put_other]
    exact req
  · simp (disch := decide) only [getLimitState,advanceData,read_put_other,read_put]
    exact congrArg some (num_inc _)
  · simp (disch := decide) only [getLimitState,advanceData,read_put_other,read_put]
    rw [BitVec.add_comm,end_index hit]
  · simp (disch := decide) only [getLimitState,originState,readSpanState,advanceData,read_put_other,read_put]
    rfl
  · simp (disch := decide) only [getLimitState,makeHeaderState,readOffsetState,
      originState,readSpanState,advanceData,read_put_other]
    exact lookup
  · simp (disch := decide) only [getLimitState,makeHeaderState,readOffsetState,
      originState,readSpanState,advanceData,read_put_other]
    exact count

end Discv5.OnNodes.RISCV64
