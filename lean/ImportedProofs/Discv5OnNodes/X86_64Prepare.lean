import ImportedProofs.Discv5OnNodes.X86_64Begin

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

open Reference.MsgField (childrenRecords)

theorem finish_prepare (o : Start l i d code initial) {r : Cpu} {xs : List Item}
    (prior : Replay initial.rip (continuation initial) s
      (makeHeaderTrace initial.rip ++
      readOffsetTrace initial.rip ((OnPong.header l)+8#64) ++
      listPointerTrace initial.rip (top l+8#64)) r)
    (h : Pinned l code initial (sitePC initial.rip 49) r)
    (cur : Cursor initial 49 r)
    (scan : Scanned l i d code (byteView initial.mem) (reader r) (byteView r.mem) (OnNodes.start i.query))
    (hit : entries i.query = some xs)
    (span : (byteView r.mem).read64 (field l i.query 2+24#64) = num (1+childrenRecords xs))
    (head : r.regs.r13 = OnPong.origin l i.query)
    (root : r.regs.rax = field l i.query 2)
    (req : r.regs.rbx = (record l (indexOf i)).base) (lookup : r.regs.r14 = (lookupAddr l i))
    (count : (byteView r.mem).read64 (top l) = (reported i)) :
    Total (Step c) (Audit auth c) (.body .prepare) s (Inv l i d code initial (.inspect (start i.query))) := by
  have index := field_index l o.before.decoded.valid hit
  let u := originState initial.rip r
  let v := u
  let t := readSpanState initial.rip (num (1+childrenRecords xs)) v
  obtain ⟨pu,cu⟩ := origin_run o.entry cur
  have tv := travel_origin initial.rip r
  have item : v.regs.rax = field l i.query 2 := root
  rw [← byteView_read64] at span
  obtain ⟨pt,ct⟩ := readSpan_run o.entry cu (congrArg (· + 24#64) item) span
  obtain ⟨pend,last⟩ := getLimit_run o.entry ct
  have step := (tv.trans (travel_readSpan initial.rip (num (1+childrenRecords xs)) v)).trans
    (travel_getLimit initial.rip t)
  have pins := step.pins h last.pc
  have origin : t.regs.r13 = OnPong.origin l i.query :=
    head
  have idx : t.regs.rbp = num (OnPong.first i.query 2) := by
    change (r.regs.rax - r.regs.r13) >>> 5 = _
    rw [root,head,index]
  apply local_step (((prior.append pu).append pt).append pend) (by intro e; cases e)
  refine ⟨pins,scan,⟨req,?_,?_,origin,lookup,count⟩⟩
  · change t.regs.rbp + 1 = _
    rw [idx,num_inc]
    rfl
  · change num (1+childrenRecords xs) + t.regs.rbp = _
    rw [idx,BitVec.add_comm,end_index hit]

theorem read_header (base v q : Word) (s : Cpu) :
    (listPointerState base q (readOffsetState base v s)).regs.r13 = s.regs.r13 + v := rfl

theorem read_root (base q : Word) (s : Cpu) :
    (listPointerState base q s).regs.rax = q := rfl

theorem kept_rbx (base v q : Word) (s : Cpu) :
    (listPointerState base q (readOffsetState base v (makeHeaderState base s))).regs.rbx = s.regs.rbx := by
  have read (u : Cpu) :
      (listPointerState base q (readOffsetState base v u)).regs.rbx = u.regs.rbx := rfl
  have move (u : Cpu) (value pc : Word) :
      (movePC u .r13 value pc).regs.rbx = u.regs.rbx := rfl
  rw [read,makeHeaderState,move]

theorem kept_r14 (base v q : Word) (s : Cpu) :
    (listPointerState base q (readOffsetState base v (makeHeaderState base s))).regs.r14 = s.regs.r14 := by
  have read (u : Cpu) :
      (listPointerState base q (readOffsetState base v u)).regs.r14 = u.regs.r14 := rfl
  have move (u : Cpu) (value pc : Word) :
      (movePC u .r13 value pc).regs.r14 = u.regs.r14 := rfl
  rw [read,makeHeaderState,move]

theorem prepare_rule (o : Start l i d code initial)
    (rows : InputRows l i initial)
    (w : Inv l i d code initial .prepare s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .prepare) s (Inv l i d code initial (.inspect (start i.query))) := by
  obtain ⟨h,clean,sel,count,root,req,lookup⟩ := w
  have dec := (o.before.keep clean).decoded
  let xs := (entries i.query).getD []
  have hit : entries i.query = some xs := (accepted sel).2.2.1
  have offset := dec.offset
  rw [← byteView_read64] at offset root
  let a := makeHeaderState initial.rip s
  let b := readOffsetState initial.rip i.query.offset a
  let r := listPointerState initial.rip (field l i.query 2) b
  obtain ⟨pa,ca⟩ := makeHeader_run o.entry (h.cursor o guard)
  have head : a.regs.r13 = OnPong.header l := by
    change s.regs.r15 + 23776 = _
    rw [h.work]; rfl
  have temp := travel_makeHeader initial.rip s
  rw [← temp.mem] at offset
  obtain ⟨pb,cb⟩ := readOffset_run (addr := OnPong.header l + 8#64) o.entry ca (congrArg (· + 8#64) head) offset
  have tb := (travel_makeHeader initial.rip s).trans (travel_readOffset initial.rip i.query.offset a)
  have sp : b.regs.rsp = top l := tb.sp.trans h.sp
  rw [← tb.mem] at root
  obtain ⟨pr,cr⟩ := listPointer_run (addr := top l + 8#64) o.entry cb (congrArg (· + 8#64) sp) root
  have tr := tb.trans (travel_listPointer initial.rip (field l i.query 2) b)
  have origin : r.regs.r13 = OnPong.origin l i.query :=
    (read_header initial.rip i.query.offset (field l i.query 2) a).trans (congrArg (· + i.query.offset) head)
  have clean' : Unchanged l (byteView initial.mem) (byteView r.mem) := by rw [tr.data]; exact clean
  have scan := begin_scan (s := r) o sel rows clean'
  have atRoot := (o.before.keep clean').decoded
  have span : (byteView r.mem).read64 (field l i.query 2+24#64) = num (1+childrenRecords xs) :=
    span_eq atRoot hit
  have prior := (pa.append pb).append pr
  have pins := tr.pins h cr.pc
  exact finish_prepare (r := r) o prior pins cr scan hit span origin
    (read_root initial.rip (field l i.query 2) b)
    ((kept_rbx initial.rip i.query.offset (field l i.query 2) s).trans req)
    ((kept_r14 initial.rip i.query.offset (field l i.query 2) s).trans lookup)
    (by rw [tr.data]; exact count)

end Discv5.OnNodes.X86_64
