import Proofs.Discv5OnAddNodeARM64Guard
import Proofs.Discv5OnAddNodeGuard

namespace Discv5.OnAddNode.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation stack setupTrace pushed savedBytes saved_length
  write_bytes_preserves_read read64_same)
open Discv5.Copy.ARM64 (writeBytes_perm)

set_option maxRecDepth 10000
set_option maxHeartbeats 900000

structure HeaderEntry (l : Layout) (s : State) : Prop where
  save : SaveEntry s
  target : l.target = .arm64
  sp : s.sp = l.sp
  work : s.readReg64 .x0 = l.workspace.base
  event : s.readReg64 .x1 = l.event.base
  size : s.mem.read64 (l.event.base+16#64) = l.lengthWord
  grant : s.mem.canRead (l.event.base+16#64) 8 = true
  read : ∀ a, l.stack.Contains a → s.mem.canRead a 1 = true

def prefixTrace (l : Layout) (s : State) : List Access :=
  setupTrace s ++ guardTrace s l.event.base

def checked (l : Layout) (s : State) := guarded s (pushed s 6) l.lengthWord

variable {l : Layout} {s : State}

theorem saved_region (h : HeaderEntry l s) : stack s = l.saved := by
  rw [stack,h.sp,Layout.saved,h.target]; rfl

theorem after_guard (v : l.Valid) (h : HeaderEntry l s) :
    Replay s.pc (continuation s) s (prefixTrace l s) (checked l s) ∧
    AfterCursor s (guardTarget l.lengthWord) (checked l s) := by
  have sub := (Layout.stack_partition v).1
  rw [← saved_region h] at sub
  have store := (setup_cursor s).2.2.1
  have words : SavedFrame s (pushed s 6).mem := by
    rw [store]
    change SavedFrame s (spilled s)
    refine saved_after (m := spilled s) h.save ?_ (fun _ _ => rfl) ?_
    · unfold spilled privateSP
      exact caller_image_after_pushes h.save (bytes := savedBytes s 6) (by rw [saved_length]; decide)
    · intro a hit
      unfold spilled privateSP
      exact write_bytes_preserves_read s.mem (stack s).base _ (savedBytes s 6) _ (h.read a (sub.2 a hit))
  have cursor : AfterCursor s 7 (pushed s 6) := ⟨rfl,h.save.running,words,rfl⟩
  have len : (pushed s 6).mem.read64 (l.event.base+16#64) = l.lengthWord := by
    rw [store]
    apply Eq.trans _ h.size
    apply read64_same
    intro j hj
    exact stack_prefix_outside h.save (bytes := savedBytes s 6) (by rw [saved_length]; decide)
      (fun hit => v.eventStack _ (Layout.length_byte v hj) (sub.2 _ hit))
  have grant : (pushed s 6).mem.canRead (l.event.base+16#64) 8 = true := by
    rw [store]
    exact write_bytes_preserves_read s.mem (stack s).base _ (savedBytes s 6) _ h.grant
  obtain ⟨run,next⟩ := guard_run h.save cursor h.event grant len
  exact ⟨(setup h.save).append run,next⟩

theorem skip (v : l.Valid) (h : HeaderEntry l s) (large : 300 < l.wire.size) :
    (∀ dec ver table, OnAddNode.reference dec ver table l.wire = .omit) ∧
    ∃ t, Replay s.pc (continuation s) s (prefixTrace l s ++ finishTrace s) t ∧
      t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
      NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s ∧
      (∀ a, ¬l.saved.Contains a → t.mem.cells a = s.mem.cells a) ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧ (prefixTrace l s ++ finishTrace s).length = 19 := by
  obtain ⟨big,ignored⟩ := Layout.oversized v large
  obtain ⟨run,cursor⟩ := after_guard v h
  rw [guardTarget,if_pos big] at cursor
  obtain ⟨t,last,pc,sp,live,mem,value,regs,x18,kept⟩ := finish h.save cursor
  refine ⟨ignored,t,run.append last,pc,sp,live,value,regs,x18,kept,?_,?_,rfl⟩
  · intro a outside
    rw [← saved_region h] at outside
    rw [mem]
    exact stack_prefix_outside h.save (bytes := savedBytes s 6) (by rw [saved_length]; decide) outside
  · intro a
    rw [mem]
    exact writeBytes_perm s.mem (stack s).base a (savedBytes s 6)

end Discv5.OnAddNode.ARM64
