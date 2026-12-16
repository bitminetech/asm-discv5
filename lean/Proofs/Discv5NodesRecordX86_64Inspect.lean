import Proofs.Discv5NodesRecordList
import Proofs.Discv5NodesRecordX86_64Total

namespace Discv5.NodesRecord.X86_64

open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation Nonvolatile platformState spills)
open Discv5.Bucket.X86_64 (read_word_unchanged)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {l : Layout} {s : Cpu}

def inspectTrace (l : Layout) (s : Cpu) (n : Address) : List Access :=
  prefixTrace l s ++ (lengthTrace s.rip l.item.base ++
    ((if 55 < n.toNat then longTrace s.rip else []) ++ totalTrace s.rip))

structure Measured (l : Layout) (s t : Cpu) (n : Address) : Prop where
  cursor : Cursor s (totalTarget (total n)) t
  mem : t.mem = (frameState s).mem
  work : t.regs.r15 = l.workspace.base
  item : t.regs.rbx = l.item.base
  request : t.regs.rbp = l.request.base
  lookup : t.regs.r12 = l.lookup
  width : t.regs.r14 = BitVec.ofNat 64 (prefixWidth n)
  size : t.regs.rax = total n
  sp : t.regs.rsp = (stack s).base
  platform : platformState t = platformState s
  shape : t.regs = { (checked l s).regs with rcx := n, r14 := BitVec.ofNat 64 (prefixWidth n), rax := total n }

theorem inspect (v : l.Valid) (h : HeaderEntry l s) (d : Descriptor l)
    (canonicalShort : canonical (sitePC s.rip 21) = true)
    (length : s.mem.readSize .q (l.item.base+16#64) = d.length) :
    ∃ t, Replay s.rip (continuation s) s (inspectTrace l s d.length) t ∧ Measured l s t d.length := by
  obtain ⟨head,cur⟩ := after_guard v h
  rw [d.list_tag] at cur
  change Cursor s 13 (checked l s) at cur
  have sub := (Layout.stack_partition v).1
  rw [← saved_region h] at sub
  have data : (frameState s).mem.readSize .q (l.item.base+16#64) = d.length := by
    apply Eq.trans _ length
    apply read_word_unchanged
    intro j hj
    exact spills_outside h.save 6 (by decide)
      (fun hit => v.workspaceStack _ (Layout.item_length v hj) (sub.2 _ hit))
  have item : (checked l s).regs.rbx = l.item.base := h.item
  obtain ⟨body,cut⟩ := length_run h.save cur item data canonicalShort
  let a := tested (checked l s) s.rip d.length
  change Cursor s (lengthTarget d.length) a at cut
  unfold inspectTrace
  have sp : a.regs.rsp = (stack s).base := (setup_cursor s).2.1
  have av : platformState a = platformState s := rfl
  by_cases long : 55 < d.length.toNat
  · rw [if_pos long]
    rw [lengthTarget,if_pos long] at cut
    obtain ⟨b,mid,next,mem,platform,regs⟩ := expand_run (n := d.length) h.save cut rfl long
    have n : b.regs.rcx = d.length := by rw [regs]; rfl
    have k : b.regs.r14 = BitVec.ofNat 64 (prefixWidth d.length) := by rw [regs]
    obtain ⟨tail,done⟩ := total_run h.save next n k h.canonicalExit
    refine ⟨_,head.append (body.append (mid.append tail)),done,mem,?_,?_,?_,?_,k,rfl,?_,platform.trans av,?_⟩
    · change b.regs.r15 = _
      rw [regs]; exact h.work
    · change b.regs.rbx = _
      rw [regs]; exact h.item
    · change b.regs.rbp = _
      rw [regs]; exact h.request
    · change b.regs.r12 = _
      rw [regs]; exact h.lookup
    · change b.regs.rsp = _
      rw [regs]; exact sp
    · simp only [measured,regs,a,tested,total]
  · rw [if_neg long]
    rw [lengthTarget,if_neg long] at cut
    have n : a.regs.rcx = d.length := rfl
    have k : a.regs.r14 = BitVec.ofNat 64 (prefixWidth d.length) := by
      rw [prefixWidth,if_pos (by omega)]
      rfl
    obtain ⟨tail,done⟩ := total_run h.save cut n k h.canonicalExit
    exact ⟨_,head.append (body.append tail),done,rfl,h.work,h.item,h.request,h.lookup,k,rfl,sp,av,by simp only [total,prefixWidth,if_pos (show d.length.toNat ≤ 55 by omega)]; rfl⟩

end Discv5.NodesRecord.X86_64
