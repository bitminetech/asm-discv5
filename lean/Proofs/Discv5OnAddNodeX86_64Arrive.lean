import Proofs.Discv5OnAddNodeX86_64Handoff
import Proofs.Discv5OnAddNodeX86_64Copy
import Proofs.Discv5OnAddNodeTransfer

namespace Discv5.OnAddNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation spills platformState)
open Discv5.Bucket.X86_64 (writeN_outside read_write_word offset_in)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

structure CopySite (l : Layout) (s t : Cpu) : Prop where
  pc : t.rip = childPC s.rip .copy
  ret : Copy.X86_64.continuation t = sitePC s.rip 20
  live : t.ms = none
  sp : t.regs.rsp = l.childSP
  dst : t.regs.rdi = l.recordData.base
  src : t.regs.rsi = l.payload.base
  len : t.regs.rdx = l.lengthWord
  work : t.regs.r15 = l.workspace.base
  record : t.regs.r12 = l.record.base
  platform : platformState t = platformState s
  header : Header l t.mem.read
  event : EventBytes l t.mem.read
  frame : ∀ a, ¬l.record.Contains a → ¬l.link.Contains a → t.mem.read a = (spills s 6).read a

theorem arrived {l : Layout} {s : Cpu} (v : l.Valid) (h : HeaderEntry l s) (small : l.wire.size ≤ 300)
    (event : EventBytes l s.mem.read) (sep : l.record.Disjoint (callerCode s))
    (valid : canonical (childPC s.rip .copy) = true) :
    ∃ t, t = handoff l s.rip (checked l s) ∧ Replay s.rip (continuation s) s (prefixTrace l s ++ prepareTrace l s.rip l.saved.base) t ∧
      CopySite l s t := by
  let u := checked l s
  let t := handoff l s.rip u
  obtain ⟨path,next⟩ := after_guard v h
  rw [guardTarget,if_neg (Layout.admitted v small)] at next
  have work : u.regs.r15 = l.workspace.base := h.work
  have src : u.regs.rbx = l.event.base := h.event
  have run := prepare_run v h.save next work src rfl sep valid
  have sp : (checked l s).regs.rsp = l.saved.base := by
    rw [← saved_region h]; exact (setup_cursor s).2.1
  rw [sp] at run
  have link : u.regs.rsp - 8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [h.target] at eq
    rw [show u.regs.rsp = l.saved.base from sp]
    exact eq
  have mem : t.mem = (preparedMemory l (spills s 6)).writeSize .q l.childSP (sitePC s.rip 20) := by
    rw [← link]
    rfl
  have ret : Copy.X86_64.continuation t = sitePC s.rip 20 := by
    rw [Copy.X86_64.continuation,mem,show t.regs.rsp = l.childSP from link,read_write_word]
  obtain ⟨header,frame⟩ := header_effect v (spills s 6)
  have outside (a : Address) (out : ¬l.link.Contains a) : t.mem.read a = (preparedMemory l (spills s 6)).read a := by
    rw [mem]
    apply writeN_outside
    intro i hi eq
    apply out
    rw [eq]
    exact offset_in (Layout.stack_partition v).2.1.1 (by rw [Layout.link,h.target]; exact hi)
  have bytes (a : Address) (out : ¬l.record.Contains a) (away : ¬l.link.Contains a) :=
    (outside a away).trans (frame a out)
  refine ⟨t,rfl,path.append run,rfl,ret,next.live,link,(record_offset l).symm,rfl,rfl,work,rfl,rfl,?_,?_,bytes⟩
  · apply header.preserve v
    intro a inside
    exact outside a (fun hit => Layout.record_stack v a inside ((Layout.stack_partition v).2.1.2 a hit))
  · apply event.preserve v
    intro a inside
    have out : ¬(stack s).Contains a := by
      rw [saved_region h]
      exact fun hit => v.eventStack a inside ((Layout.stack_partition v).1.2 a hit)
    exact (bytes a (fun hit => Layout.record_event v a hit inside)
      (fun hit => v.eventStack a inside ((Layout.stack_partition v).2.1.2 a hit))).trans
        (spills_outside h.save 6 (by decide) out)

end Discv5.OnAddNode.X86_64
