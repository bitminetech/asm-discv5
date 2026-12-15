import Proofs.Discv5OnAddNodeARM64Handoff
import Proofs.Discv5OnAddNodeARM64Copy
import Proofs.Discv5OnAddNodeTransfer

namespace Discv5.OnAddNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation pushed stack savedBytes saved_length)
open Discv5.Copy.ARM64 (writeBytes_allPerm writeBytes_perm)

set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

structure CopySite (l : Layout) (s t : State) : Prop where
  pc : t.pc = childPC s.pc .copy
  ret : t.readReg64 .lr = sitePC s.pc 23
  live : t.status = .Running
  sp : t.sp = l.childSP
  dst : t.readReg64 .x0 = l.recordData.base
  src : t.readReg64 .x1 = l.payload.base
  len : t.readReg64 .x2 = l.lengthWord
  work : t.readReg64 (.gpr 28) = l.workspace.base
  record : t.readReg64 (.gpr 21) = l.record.base
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  platform : NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s
  header : Header l t.mem.read8
  event : EventBytes l t.mem.read8
  frame : ∀ a, ¬l.record.Contains a → t.mem.cells a = (spilled s).cells a
  perm : ∀ a, t.mem.perm a = s.mem.perm a
  memory : t.mem = preparedMemory l (spilled s)

variable {l : Layout} {s : State}

theorem spilled_cells (entry : SaveEntry s) {a : Address} (out : ¬(stack s).Contains a) :
    (spilled s).cells a = s.mem.cells a := by
  unfold spilled privateSP
  exact stack_prefix_outside entry (bytes := savedBytes s 6) (by rw [saved_length]; decide) out

theorem spilled_perm (s : State) (a : Address) : (spilled s).perm a = s.mem.perm a := by
  unfold spilled privateSP
  exact writeBytes_perm s.mem (stack s).base a (savedBytes s 6)

theorem arrived (v : l.Valid) (h : HeaderEntry l s) (small : l.wire.size ≤ 300)
    (event : EventBytes l s.mem.read8) (sep : l.record.Disjoint (callerCode s))
    (write : s.mem.canWrite l.workspace.base l.workspace.size = true) :
    ∃ t, t = handoff l s.pc (checked l s) ∧ Replay s.pc (continuation s) s (prefixTrace l s ++ prepareTrace l s.pc) t ∧
      CopySite l s t := by
  let u := checked l s
  let t := handoff l s.pc u
  obtain ⟨path,next⟩ := after_guard v h
  rw [guardTarget,if_neg (Layout.admitted v small)] at next
  have cursor : Cursor s 12 u := ⟨next.pc,next.live,next.saved.loaded⟩
  have mem : u.mem = spilled s := (setup_cursor s).2.2.1
  have grant (off : Nat) (fit : off+8 ≤ 24) :
      u.mem.canWrite (l.record.base + BitVec.ofNat 64 off) 8 = true := by
    rw [mem]
    unfold spilled Memory.canWrite
    rw [writeBytes_allPerm]
    have whole : s.mem.canWrite l.record.base 328 = true :=
      subgrant (off := 10688) write (by have := v.workspaceRoom; omega)
    exact subgrant whole (by omega)
  have work : u.readReg64 (.gpr 28) = l.workspace.base := h.work
  have src : u.readReg64 (.gpr 19) = l.event.base := h.event
  have run := prepare_run v h.save cursor work src rfl sep grant
  have post : t.mem = preparedMemory l u.mem := rfl
  obtain ⟨header,frame,perm⟩ := header_effect v (spilled s)
  have cells (a : Address) (out : ¬l.record.Contains a) : t.mem.cells a = (spilled s).cells a := by
    rw [post,mem]
    exact frame a out
  refine ⟨t,rfl,path.append run,rfl,rfl,cursor.live,?_,?_,rfl,rfl,work,rfl,rfl,rfl,?_,?_,cells,?_,by rw [post,mem]⟩
  · have sp : t.sp = (stack s).base := next.sp
    rw [sp,saved_region h,Layout.saved,Layout.childSP,h.target]; rfl
  · rw [record_offset]; rfl
  · rw [post,mem]; exact header
  · apply event.preserve v
    intro a inside
    have out : ¬(stack s).Contains a := by
      rw [saved_region h]
      exact fun hit => v.eventStack a inside ((Layout.stack_partition v).1.2 a hit)
    have eq := (cells a (fun hit => Layout.record_event v a hit inside)).trans
      (spilled_cells h.save out)
    rw [Memory.read8,Memory.read8,eq]
  · intro a
    rw [post,mem,perm]
    exact spilled_perm s a

end Discv5.OnAddNode.ARM64
