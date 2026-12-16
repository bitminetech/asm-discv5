import Proofs.Discv5NodesRecordList
import Proofs.Discv5NodesRecordARM64Total

namespace Discv5.NodesRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation stack pushed savedBytes saved_length
  write_bytes_preserves_read read64_same)
open Discv5.Copy.ARM64 (writeBytes_perm)
open Discv5.NodeFind.ARM64 (keptMachine)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {l : Layout} {s : State}

def inspectTrace (l : Layout) (s : State) (n : Address) : List Access :=
  prefixTrace l s ++ (lengthTrace s.pc l.item.base ++
    ((if 55 < n.toNat then longTrace s.pc else []) ++ totalTrace s.pc))

structure Measured (l : Layout) (s t : State) (n : Address) : Prop where
  cursor : AfterCursor s (totalTarget (total n)) t
  mem : t.mem = (pushed s 6).mem
  work : t.readReg64 (.gpr 28) = l.workspace.base
  item : t.readReg64 (.gpr 19) = l.item.base
  request : t.readReg64 (.gpr 20) = l.request.base
  lookup : t.readReg64 (.gpr 21) = l.lookup
  width : t.readReg64 (.gpr 23) = BitVec.ofNat 64 (prefixWidth n)
  size : t.readReg64 (.gpr 24) = total n
  arg : t.readReg64 .x0 = s.readReg64 .x0
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  platform : keptMachine t = keptMachine s
  shape : let a := tested (checked l s) s.pc n
    t = measured (if 55 < n.toNat then expanded a s.pc n else a) s.pc (total n)

theorem inspect (v : l.Valid) (h : HeaderEntry l s) (d : Descriptor l)
    (grant : s.mem.canRead (l.item.base+16#64) 8 = true)
    (length : s.mem.read64 (l.item.base+16#64) = d.length) :
    ∃ t, Replay s.pc (continuation s) s (inspectTrace l s d.length) t ∧ Measured l s t d.length := by
  obtain ⟨head,cur⟩ := after_guard v h
  rw [d.list_tag] at cur
  change AfterCursor s 14 (checked l s) at cur
  have sub := (Layout.stack_partition v).1
  rw [← saved_region h] at sub
  have data : (pushed s 6).mem.read64 (l.item.base+16#64) = d.length := by
    rw [(setup_cursor s).2.2.1]
    apply Eq.trans _ length
    apply read64_same
    intro j hj
    exact stack_prefix_outside h.save (bytes := savedBytes s 6) (by rw [saved_length]; decide)
      (fun hit => v.workspaceStack _ (Layout.item_length v hj) (sub.2 _ hit))
  have readable : (pushed s 6).mem.canRead (l.item.base+16#64) 8 = true := by
    rw [(setup_cursor s).2.2.1]
    exact write_bytes_preserves_read s.mem (stack s).base _ (savedBytes s 6) _ grant
  have item : (checked l s).readReg64 (.gpr 19) = l.item.base := h.item
  obtain ⟨body,cut⟩ := length_run h.save cur item readable data
  let a := tested (checked l s) s.pc d.length
  change AfterCursor s (lengthTarget d.length) a at cut
  unfold inspectTrace
  by_cases long : 55 < d.length.toNat
  · rw [if_pos long]
    rw [lengthTarget,if_pos long] at cut
    obtain ⟨mid,next⟩ := expand_run h.save cut rfl long
    let b := expanded a s.pc d.length
    have n : b.readReg64 (.gpr 11) = d.length := rfl
    have k : b.readReg64 (.gpr 23) = BitVec.ofNat 64 (prefixWidth d.length) := rfl
    obtain ⟨tail,done⟩ := total_run h.save next n k
    exact ⟨_,head.append (body.append (mid.append tail)),done,rfl,h.work,h.item,h.request,h.lookup,
      k,rfl,rfl,rfl,rfl,by dsimp only; rw [if_pos long]; rfl⟩
  · rw [if_neg long]
    rw [lengthTarget,if_neg long] at cut
    have n : a.readReg64 (.gpr 11) = d.length := rfl
    have k : a.readReg64 (.gpr 23) = BitVec.ofNat 64 (prefixWidth d.length) := by
      rw [prefixWidth,if_pos (by omega)]
      rfl
    obtain ⟨tail,done⟩ := total_run h.save cut n k
    exact ⟨_,head.append (body.append tail),done,rfl,h.work,h.item,h.request,h.lookup,k,rfl,rfl,rfl,rfl,by dsimp only; rw [if_neg long]; rfl⟩

end Discv5.NodesRecord.ARM64
