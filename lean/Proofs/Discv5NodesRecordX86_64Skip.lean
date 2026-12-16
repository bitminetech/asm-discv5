import Proofs.Discv5NodesRecordX86_64Guard
import Proofs.Discv5NodesRecordGuard

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation Nonvolatile platformState spills)
open Discv5.Bucket.X86_64 (read_word_unchanged)

set_option maxRecDepth 10000
set_option maxHeartbeats 900000

structure HeaderEntry (l : Layout) (s : Cpu) : Prop where
  save : SaveEntry s
  target : l.target = .x86_64
  sp : s.regs.rsp = l.sp
  work : s.regs.rdi = l.workspace.base
  item : s.regs.rsi = l.item.base
  request : s.regs.rdx = l.request.base
  lookup : s.regs.rcx = l.lookup
  kind : s.mem.readSize .q (l.item.base) = l.tag
  canonicalExit : canonical (sitePC s.rip 96) = true
  canonicalReturn : canonical (continuation s) = true
  linkExtent : s.regs.rsp.toNat + 8 ≤ 2^64

def prefixTrace (l : Layout) (s : Cpu) : List Access :=
  (prologueTrace s 6 ++ [observe (afterPush s 6) (instructionAt 6)]) ++ guardTrace s l.item.base

def checked (l : Layout) (s : Cpu) := guarded s (frameState s) l.tag

variable {l : Layout} {s : Cpu}

theorem saved_region (h : HeaderEntry l s) : stack s = l.saved := by
  rw [stack,h.sp,Layout.saved,h.target]; rfl

theorem after_guard (v : l.Valid) (h : HeaderEntry l s) :
    Replay s.rip (continuation s) s (prefixTrace l s) (checked l s) ∧
    Cursor s (guardTarget l.tag) (checked l s) := by
  have sub := (Layout.stack_partition v).1
  rw [← saved_region h] at sub
  have cursor : Cursor s 7 (frameState s) :=
    ⟨(setup_cursor s).1,h.save.running,afterPush_image h.save 6 (by decide)⟩
  have len : (frameState s).mem.readSize .q (l.item.base) = l.tag := by
    apply Eq.trans _ h.kind
    apply read_word_unchanged
    intro j hj
    exact spills_outside h.save 6 (by decide)
      (fun hit => v.workspaceStack _ (Layout.tag_workspace v hj) (sub.2 _ hit))
  obtain ⟨run,next⟩ := guard_run h.save cursor h.item len h.canonicalExit
  exact ⟨(setup h.save).append run,next⟩

theorem skip (v : l.Valid) (h : HeaderEntry l s) {b : ByteArray} (isBytes : l.descriptor = .bytes b) :
    (∀ dec ver input, NodesRecord.reference dec ver input l.descriptor = ignored input) ∧
    ∃ t, Replay s.rip (continuation s) s (prefixTrace l s ++ finishTrace s) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧
      t.regs.rax = s.regs.rax ∧ Nonvolatile s t ∧ platformState t = platformState s ∧
      (∀ a, ¬l.saved.Contains a → t.mem.read a = s.mem.read a) ∧
      (prefixTrace l s ++ finishTrace s).length = 21 := by
  obtain ⟨big,ignored⟩ := Layout.bytes_case b isBytes
  obtain ⟨run,cursor⟩ := after_guard v h
  rw [guardTarget,if_pos big] at cursor
  have sp : (checked l s).regs.rsp = (stack s).base := (setup_cursor s).2.1
  obtain ⟨saved,link⟩ := saved_after (m := (checked l s).mem) h.save
    (fun _ _ => rfl) (fun _ _ => rfl) h.linkExtent
  obtain ⟨t,last,pc,rsp,live,mem,value,regs,platform⟩ :=
    finish h.save cursor sp saved h.canonicalReturn link
  refine ⟨ignored,t,run.append last,pc,rsp,live,value,regs,platform,?_,rfl⟩
  intro a outside
  rw [← saved_region h] at outside
  rw [mem]
  exact spills_outside h.save 6 (by decide) outside

end Discv5.NodesRecord.X86_64
