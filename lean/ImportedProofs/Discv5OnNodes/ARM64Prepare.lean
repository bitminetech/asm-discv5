import ImportedProofs.Discv5OnNodes.ARM64Begin

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

variable {c : Driver l i d code initial}

open Reference.MsgField (childrenRecords)

theorem finish_prepare (o : Start l i d code initial) {r : State} {xs : List Item}
    (prior : Replay initial.pc (continuation initial) s
      (makeHeaderTrace initial.pc ++
      readOffsetTrace initial.pc ((OnPong.header l)+8#64)) r)
    (h : Pinned l code initial (sitePC initial.pc 56) r)
    (cur : Cursor initial 56 r)
    (scan : Scanned l i d code initial.mem (reader r) r.mem (OnNodes.start i.query))
    (hit : entries i.query = some xs)
    (span : r.mem.read64 (field l i.query 2+24#64) = num (1+childrenRecords xs))
    (head : r.readReg64 (.gpr 22) = OnPong.header l)
    (offset : r.readReg64 (.gpr 9) = i.query.offset)
    (root : r.readReg64 (.gpr 24) = field l i.query 2)
    (req : r.readReg64 (.gpr 19) = (record l (indexOf i)).base) (lookup : r.readReg64 (.gpr 23) = (lookupAddr l i))
    (count : r.readReg64 (.gpr 25) = (reported i))
    (readCount : r.mem.canRead (field l i.query 2+24#64) 8 = true) :
    Total (Step c) (Audit c) (.body .prepare) s (Inv l i d code initial (.inspect (start i.query))) := by
  have index := field_index l o.before.decoded.valid hit
  let u := originState initial.pc r
  let v := update u 20 (u.readReg64 (.gpr 20) >>> 5) (sitePC initial.pc 59)
  let t := readSpanState initial.pc (num (1+childrenRecords xs)) v
  obtain ⟨pu,cu⟩ := origin_run o.entry cur
  obtain ⟨pr,cr⟩ := index_run o.entry cu
  have shift : Travel u v := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have tv := (travel_origin initial.pc r).trans shift
  have item : v.readReg64 (.gpr 24) = field l i.query 2 := root
  obtain ⟨pt,ct⟩ := readSpan_run o.entry cr (congrArg (· + 24#64) item) span readCount
  obtain ⟨pend,last⟩ := getLimit_run o.entry ct
  have step := (tv.trans (travel_readSpan initial.pc (num (1+childrenRecords xs)) v)).trans
    (travel_getLimit initial.pc t)
  have pins := step.pins h last.pc
  have origin : t.readReg64 (.gpr 22) = OnPong.origin l i.query :=
    show r.readReg64 (.gpr 22) + r.readReg64 (.gpr 9) = _ by rw [head,offset]; rfl
  have idx : t.readReg64 (.gpr 20) = num (OnPong.first i.query 2) := by
    change (r.readReg64 (.gpr 24) - (r.readReg64 (.gpr 22) + r.readReg64 (.gpr 9))) >>> 5 = _
    rw [root,head,offset]; exact index
  apply local_step ((((prior.append pu).append pr).append pt).append pend) (by intro e; cases e)
  refine ⟨pins,scan,⟨req,?_,?_,origin,lookup,count⟩⟩
  · change t.readReg64 (.gpr 20) + 1 = _
    rw [idx,num_inc]
    rfl
  · change t.readReg64 (.gpr 20) + num (1+childrenRecords xs) = _
    rw [idx,end_index hit]

theorem read_header (base v : Word) (s : State) :
    (readOffsetState base v s).readReg64 (.gpr 22) = s.readReg64 (.gpr 22) := rfl

theorem read_relative (base v : Word) (s : State) :
    (readOffsetState base v s).readReg64 (.gpr 9) = v := rfl

theorem kept_24 (base v : Word) (s : State) :
    (readOffsetState base v (makeHeaderState base s)).readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
  have read (u : State) : (readOffsetState base v u).readReg64 (.gpr 24) = u.readReg64 (.gpr 24) := rfl
  have move (u : State) (value pc : Word) :
      (update u 22 value pc).readReg64 (.gpr 24) = u.readReg64 (.gpr 24) := rfl
  rw [read,makeHeaderState,move,move]

theorem kept_19 (base v : Word) (s : State) :
    (readOffsetState base v (makeHeaderState base s)).readReg64 (.gpr 19) = s.readReg64 (.gpr 19) := by
  have read (u : State) : (readOffsetState base v u).readReg64 (.gpr 19) = u.readReg64 (.gpr 19) := rfl
  have move (u : State) (value pc : Word) :
      (update u 22 value pc).readReg64 (.gpr 19) = u.readReg64 (.gpr 19) := rfl
  rw [read,makeHeaderState,move,move]

theorem kept_23 (base v : Word) (s : State) :
    (readOffsetState base v (makeHeaderState base s)).readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  have read (u : State) : (readOffsetState base v u).readReg64 (.gpr 23) = u.readReg64 (.gpr 23) := rfl
  have move (u : State) (value pc : Word) :
      (update u 22 value pc).readReg64 (.gpr 23) = u.readReg64 (.gpr 23) := rfl
  rw [read,makeHeaderState,move,move]

theorem kept_25 (base v : Word) (s : State) :
    (readOffsetState base v (makeHeaderState base s)).readReg64 (.gpr 25) = s.readReg64 (.gpr 25) := by
  have read (u : State) : (readOffsetState base v u).readReg64 (.gpr 25) = u.readReg64 (.gpr 25) := rfl
  have move (u : State) (value pc : Word) :
      (update u 22 value pc).readReg64 (.gpr 25) = u.readReg64 (.gpr 25) := rfl
  rw [read,makeHeaderState,move,move]

theorem prepare_rule (o : Start l i d code initial)
    (rows : InputRows l i initial)
    (w : Inv l i d code initial .prepare s) (guard : Guard initial s)
    (read : s.mem.canRead (OnPong.header l+8#64) 8 = true)
    (readCount : s.mem.canRead (field l i.query 2+24#64) 8 = true) :
    Total (Step c) (Audit c) (.body .prepare) s (Inv l i d code initial (.inspect (start i.query))) := by
  obtain ⟨h,clean,sel,count,root,req,lookup⟩ := w
  have dec := (o.before.keep clean).decoded
  let xs := (entries i.query).getD []
  have hit : entries i.query = some xs := (accepted sel).2.2.1
  have offset := dec.offset
  let a := makeHeaderState initial.pc s
  let b := readOffsetState initial.pc i.query.offset a
  obtain ⟨pa,ca⟩ := makeHeader_run o.entry (h.cursor o guard)
  have head : a.readReg64 (.gpr 22) = OnPong.header l := by
    change s.readReg64 (.gpr 28) + 23776 = _
    rw [h.work]; rfl
  have temp := travel_makeHeader initial.pc s
  rw [← temp.mem] at offset read
  obtain ⟨pb,cb⟩ := readOffset_run (addr := OnPong.header l + 8#64) o.entry ca (congrArg (· + 8#64) head) offset read
  have tb := (travel_makeHeader initial.pc s).trans (travel_readOffset initial.pc i.query.offset a)
  have clean' : Unchanged l initial.mem b.mem := by rw [tb.data]; exact clean
  have scan := begin_scan (s := b) o sel rows clean'
  have atRoot := (o.before.keep clean').decoded
  have span : b.mem.read64 (field l i.query 2+24#64) = num (1+childrenRecords xs) :=
    span_eq atRoot hit
  have prior := pa.append pb
  have pins := tb.pins h cb.pc
  exact finish_prepare (r := b) o prior pins cb scan hit span
    ((read_header initial.pc i.query.offset a).trans head) (read_relative initial.pc i.query.offset a)
    ((kept_24 initial.pc i.query.offset s).trans root) ((kept_19 initial.pc i.query.offset s).trans req)
    ((kept_23 initial.pc i.query.offset s).trans lookup) ((kept_25 initial.pc i.query.offset s).trans count)
    (by rw [tb.mem]; exact readCount)

end Discv5.OnNodes.ARM64
