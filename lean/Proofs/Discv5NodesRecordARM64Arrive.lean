import Proofs.Discv5NodesRecordARM64Handoff
import Proofs.Discv5NodesRecordARM64Copy
import Proofs.Discv5ENREndpointARM64Memory

namespace Discv5.NodesRecord.ARM64
open Discv5.OnAddNode (window_base Target RecordAt observeBytes observe_succ opposite)
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read64_same pushed stack savedBytes saved_length)
open Discv5.Copy.ARM64 (writeBytes_allPerm writeBytes_perm)

set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

structure CopySite {l : Layout} (d : Descriptor l) (s t : State) : Prop where
  pc : t.pc = childPC s.pc .copy
  ret : t.readReg64 .lr = sitePC s.pc 41
  live : t.status = .Running
  sp : t.sp = l.childSP
  dst : t.readReg64 .x0 = d.recordData.base
  src : t.readReg64 .x1 = d.inputSpan.base
  len : t.readReg64 .x2 = d.lengthWord
  work : t.readReg64 (.gpr 28) = l.workspace.base
  record : t.readReg64 (.gpr 22) = l.record.base
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  platform : NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s
  request : t.readReg64 (.gpr 20) = l.request.base
  lookup : t.readReg64 (.gpr 21) = l.lookup
  header : Header l t.mem.read8 d.lengthWord
  event : WireBytes d t.mem.read8
  frame : ∀ a, ¬l.record.Contains a → t.mem.cells a = (spilled s).cells a
  perm : ∀ a, t.mem.perm a = s.mem.perm a
  memory : t.mem = preparedMemory l d.lengthWord (spilled s)
  setup : ∃ u, Measured l s u d.length ∧
    t = handoff (headerState l d.lengthWord s.pc u) s.pc l.workspace.base l.record.base (BitVec.ofNat 64 d.payload)
    (BitVec.ofNat 64 (prefixWidth d.length)) d.lengthWord

variable {l : Layout} {d : Descriptor l} {s : State}

theorem spilled_cells (entry : SaveEntry s) {a : Address} (out : ¬(stack s).Contains a) :
    (spilled s).cells a = s.mem.cells a := by
  unfold spilled privateSP
  exact stack_prefix_outside entry (bytes := savedBytes s 6) (by rw [saved_length]; decide) out

theorem spilled_perm (s : State) (a : Address) : (spilled s).perm a = s.mem.perm a := by
  unfold spilled privateSP
  exact writeBytes_perm s.mem (stack s).base a (savedBytes s 6)

def arriveTrace (d : Descriptor l) (s : State) :=
  inspectTrace l s d.length ++ (headerTrace l s.pc ++ handoffTrace s.pc l.item.base)

theorem arrived (v : l.Valid) (h : HeaderEntry l s) (small : d.wire.size ≤ 300)
    (event : WireBytes d s.mem.read8) (sep : l.record.Disjoint (callerCode s))
    (write : s.mem.canWrite l.workspace.base l.workspace.size = true)
    (grantLen : s.mem.canRead (l.item.base+16#64) 8 = true)
    (length : s.mem.read64 (l.item.base+16#64) = d.length)
    (grantOff : s.mem.canRead (l.item.base+8#64) 8 = true)
    (offset : s.mem.read64 (l.item.base+8#64) = BitVec.ofNat 64 d.payload) :
    ∃ t, Replay s.pc (continuation s) s (arriveTrace d s) t ∧ CopySite d s t := by
  obtain ⟨u,path,done⟩ := inspect v h d grantLen length
  have next := done.cursor
  rw [totalTarget,d.total_word v,Descriptor.lengthWord,d.source_count v,if_neg (Nat.not_lt.mpr small)] at next
  have cursor : Cursor s 26 u := ⟨next.pc,next.live,next.saved.loaded⟩
  have mem : u.mem = spilled s := done.mem.trans (setup_cursor s).2.2.1
  have grant (off : Nat) (fit : off+8 ≤ 24) :
      u.mem.canWrite (l.record.base + BitVec.ofNat 64 off) 8 = true := by
    rw [mem]
    unfold spilled Memory.canWrite
    rw [writeBytes_allPerm]
    have whole : s.mem.canWrite l.record.base 328 = true :=
      subgrant (off := 10688) write (by have := v.workspaceRoom; omega)
    exact subgrant whole (by omega)
  let m := headerState l d.lengthWord s.pc u
  obtain ⟨head,cut⟩ := header_run v h.save cursor done.work (done.size.trans (d.total_word v)) sep grant
  change Cursor s 33 m at cut
  have post : m.mem = preparedMemory l d.lengthWord (spilled s) := by
    change preparedMemory l d.lengthWord u.mem = _
    rw [mem]
  obtain ⟨header,frame,perm⟩ := header_effect v d.lengthWord (spilled s)
  have cells (a : Address) (out : ¬l.record.Contains a) : m.mem.cells a = (spilled s).cells a := by
    rw [post]; exact frame a out
  have outside (a : Address) (inWork : l.workspace.Contains a) (out : ¬l.record.Contains a) :
      m.mem.cells a = s.mem.cells a := by
    apply (cells a out).trans
    apply spilled_cells h.save
    rw [saved_region h]
    exact fun hit => v.workspaceStack a inWork ((Layout.stack_partition v).1.2 a hit)
  have same (i : Nat) (hi : i < 8) := outside _ (Layout.item_offset v hi).1 (Layout.item_offset v hi).2
  have read := (ENREndpoint.ARM64.canRead_same _ _ same).trans grantOff
  have data := (read64_same same).trans offset
  let t := handoff m s.pc l.workspace.base l.record.base (BitVec.ofNat 64 d.payload)
    (BitVec.ofNat 64 (prefixWidth d.length)) d.lengthWord
  have run := handoff_run h.save cut done.item done.work (show m.readReg64 (.gpr 22) = l.record.base from rfl)
    (done.size.trans (d.total_word v)) done.width read data
  refine ⟨t,path.append (head.append run),rfl,rfl,cursor.live,?_,rfl,d.source_addr v,rfl,done.work,rfl,
    done.x18,done.platform,done.request,done.lookup,?_,?_,cells,?_,post,⟨u,done,rfl⟩⟩
  · have sp : t.sp = (stack s).base := next.sp
    rw [sp,saved_region h,Layout.saved,Layout.childSP,h.target]; rfl
  · change Header l m.mem.read8 _
    rw [post]; exact header
  · apply event.preserve v
    intro a inside
    have eq := outside a ((Layout.message_inside v).2 a inside) (Layout.message_record v a inside)
    change m.mem.read8 a = s.mem.read8 a
    rw [Memory.read8,Memory.read8,eq]
  · intro a
    change m.mem.perm a = _
    rw [post,perm]
    exact spilled_perm s a

end Discv5.NodesRecord.ARM64
