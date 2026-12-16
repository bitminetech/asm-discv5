import Proofs.Discv5NodesRecordX86_64Handoff
import Proofs.Discv5NodesRecordX86_64Copy

namespace Discv5.NodesRecord.X86_64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation spills platformState)
open Discv5.Bucket.X86_64 (writeN_outside read_word_unchanged read_write_word offset_in)

set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

def savedMemory (s : Cpu) (size : Address) :=
  (spills s 6).writeSize .q (stack s).base size

structure CopySite {l : Layout} (d : Descriptor l) (s t : Cpu) : Prop where
  pc : t.rip = childPC s.rip .copy
  ret : Copy.X86_64.continuation t = sitePC s.rip 35
  live : t.ms = none
  sp : t.regs.rsp = l.childSP
  dst : t.regs.rdi = d.recordData.base
  src : t.regs.rsi = d.inputSpan.base
  len : t.regs.rdx = d.lengthWord
  work : t.regs.r15 = l.workspace.base
  record : t.regs.r13 = l.record.base
  platform : platformState t = platformState s
  request : t.regs.rbp = l.request.base
  lookup : t.regs.r12 = l.lookup
  header : Header l t.mem.read d.lengthWord
  event : WireBytes d t.mem.read
  frame : ∀ a, ¬l.record.Contains a → ¬l.link.Contains a → t.mem.read a = (savedMemory s d.lengthWord).read a
  setup : ∃ u, Measured l s u d.length ∧
    t = handoff (headerState l d.lengthWord s.rip u) s.rip (l.workspace.base+BitVec.ofNat 64 d.payload+9408#64)
    (BitVec.ofNat 64 (prefixWidth d.length)) l.record.base d.lengthWord

variable {l : Layout} {d : Descriptor l} {s : Cpu}

theorem local_outside (entry : SaveEntry s) {a size : Address} (out : ¬(stack s).Contains a) :
    (savedMemory s size).read a = s.mem.read a := by
  apply Eq.trans _ (spills_outside entry 6 (by decide) out)
  apply writeN_outside
  intro i hi eq
  apply out
  rw [eq]
  have valid : (stack s).Valid := by
    have low := entry.stackLower
    have upper := s.regs.rsp.isLt
    change (s.regs.rsp-72#64).toNat + 72 ≤ 2^64
    rw [show (s.regs.rsp-72#64).toNat = s.regs.rsp.toNat - 72 from BitVec.toNat_sub_of_le low]
    omega
  change i < 8 at hi
  exact offset_in valid (by change i < 72; omega)

def arriveTrace (d : Descriptor l) (s : Cpu) :=
  inspectTrace l s d.length ++ (headerTrace l s.rip (stack s).base ++
    handoffTrace s.rip l.item.base (stack s).base)

theorem handoff_regs (m : Cpu) (base addr width record size : Address) :
    let t := handoff m base addr width record size
    t.rip = childPC base .copy ∧ Copy.X86_64.continuation t = sitePC base 35 ∧
    t.ms = m.ms ∧ t.regs.rsp = m.regs.rsp - 8#64 ∧ t.regs.rdi = record + 24#64 ∧
    t.regs.rsi = addr-width ∧ t.regs.rdx = size ∧ t.regs.r15 = m.regs.r15 ∧
    t.regs.r13 = m.regs.r13 ∧ platformState t = platformState m ∧
    t.regs.rbp = m.regs.rbp ∧ t.regs.r12 = m.regs.r12 ∧
    t.mem = m.mem.writeSize .q (m.regs.rsp - 8#64) (sitePC base 35) := by
  intro t
  have sp : t.regs.rsp = m.regs.rsp - 8#64 := rfl
  have mem : t.mem = m.mem.writeSize .q (m.regs.rsp - 8#64) (sitePC base 35) := rfl
  refine ⟨rfl,?_,rfl,sp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,mem⟩
  rw [Copy.X86_64.continuation,mem,sp,read_write_word]

theorem arrived (v : l.Valid) (h : HeaderEntry l s) (small : d.wire.size ≤ 300)
    (event : WireBytes d s.mem.read) (sep : l.record.Disjoint (callerCode s))
    (canonicalShort : canonical (sitePC s.rip 21) = true)
    (length : s.mem.readSize .q (l.item.base+16#64) = d.length)
    (offset : s.mem.readSize .q (l.item.base+8#64) = BitVec.ofNat 64 d.payload)
    (valid : canonical (childPC s.rip .copy) = true) :
    ∃ t, Replay s.rip (continuation s) s (arriveTrace d s) t ∧ CopySite d s t := by
  obtain ⟨u,path,done⟩ := inspect v h d canonicalShort length
  have cursor := done.cursor
  rw [totalTarget,d.total_word v,Descriptor.lengthWord,d.source_count v,if_neg (Nat.not_lt.mpr small)] at cursor
  have sub := (Layout.stack_partition v).1
  rw [← saved_region h] at sub
  have localSlot (i : Nat) (hi : i < 8) : (stack s).Contains (u.regs.rsp + BitVec.ofNat 64 i) := by
    rw [done.sp]
    exact offset_in sub.1 (by change i < 72; omega)
  let m := headerState l d.lengthWord s.rip u
  obtain ⟨head,cut⟩ := header_run v h.save cursor done.work (done.size.trans (d.total_word v))
    sep (fun i hi => h.save.stackSeparate _ (localSlot i hi))
  change Cursor s 29 m at cut
  rw [done.sp] at head
  have localEq : localMemory u d.lengthWord = savedMemory s d.lengthWord := by
    rw [localMemory,done.sp,done.mem]; rfl
  have post : m.mem = preparedMemory l d.lengthWord (savedMemory s d.lengthWord) :=
    congrArg (preparedMemory l d.lengthWord) localEq
  obtain ⟨header,frame⟩ := header_effect v d.lengthWord (savedMemory s d.lengthWord)
  have outside (a : Address) (out : ¬l.record.Contains a) :
      m.mem.read a = (savedMemory s d.lengthWord).read a := by rw [post,frame a out]
  have data : m.mem.readSize .q (l.item.base+8#64) = BitVec.ofNat 64 d.payload := by
    apply Eq.trans _ offset
    apply read_word_unchanged
    intro i hi
    apply (outside _ (Layout.item_offset v hi).2).trans
    exact local_outside h.save (fun hit => v.workspaceStack _ (Layout.item_offset v hi).1 (sub.2 _ hit))
  have sp : m.regs.rsp = (stack s).base := done.sp
  have size : m.mem.readSize .q m.regs.rsp = d.lengthWord := by
    have sq : m.regs.rsp = u.regs.rsp := rfl
    rw [sq]
    have kept := read_word_unchanged (a := m.mem) (b := savedMemory s d.lengthWord) u.regs.rsp
      (fun i hi => outside _ (fun hit => Layout.record_stack v _ hit (sub.2 _ (localSlot i hi))))
    rw [kept,done.sp,savedMemory,read_write_word]
  let t := handoff m s.rip (l.workspace.base+BitVec.ofNat 64 d.payload+9408#64)
    (BitVec.ofNat 64 (prefixWidth d.length)) l.record.base d.lengthWord
  have run := handoff_run h.save cut done.item done.work (show m.regs.r13 = l.record.base from rfl)
    done.width data size valid
  rw [sp] at run
  have link : m.regs.rsp - 8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [sp,saved_region h]
    exact eq
  obtain ⟨pc,ret,live,stackEq,dst,src,count,work,record,platform,request,lookup,mem⟩ :=
    handoff_regs m s.rip (l.workspace.base+BitVec.ofNat 64 d.payload+9408#64)
      (BitVec.ofNat 64 (prefixWidth d.length)) l.record.base d.lengthWord
  rw [link] at mem
  change t.mem = _ at mem
  have pushed (a : Address) (out : ¬l.link.Contains a) : t.mem.read a = m.mem.read a := by
    rw [mem]
    apply writeN_outside
    intro i hi eq
    apply out
    rw [eq]
    exact offset_in (Layout.stack_partition v).2.1.1 (by rw [Layout.link,h.target]; exact hi)
  have bytes (a : Address) (out : ¬l.record.Contains a) (away : ¬l.link.Contains a) :=
    (pushed a away).trans (outside a out)
  refine ⟨t,path.append (head.append run),pc,ret,live.trans cursor.live,stackEq.trans link,
    dst,?_,count,work.trans done.work,record,platform.trans done.platform,request.trans done.request,
    lookup.trans done.lookup,?_,?_,bytes,⟨u,done,rfl⟩⟩
  · apply src.trans
    rw [BitVec.add_assoc,BitVec.add_comm l.workspace.base]
    exact d.source_addr v
  · apply header.preserve v
    intro a inside
    rw [← post]
    exact pushed a (fun hit => Layout.record_stack v a inside ((Layout.stack_partition v).2.1.2 a hit))
  · apply event.preserve v
    intro a inside
    have hit := (Layout.message_inside v).2 _ inside
    have outer := v.workspaceStack a hit
    exact (bytes a (Layout.message_record v a inside)
      (fun k => outer ((Layout.stack_partition v).2.1.2 a k))).trans
        (local_outside h.save (fun k => outer (sub.2 a k)))

end Discv5.NodesRecord.X86_64
