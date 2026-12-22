import ImportedProofs.Discv5SendMessage.ARM64EncoderPermissions
import ImportedProofs.Discv5SendMessage.ARM64Loader

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


structure EncoderGrants (c : Context l i code) (initial : State) : Prop where
  output : ∀ {s}, AtHeader c initial s →
    ∀ off : Nat, off+8 ≤ 24 → s.mem.canWrite (l.output.base+BitVec.ofNat 64 off) 8 = true
  reads : ∀ {s}, AtHeader c initial s → ReadAccess (encodeStart initial.pc l s) l
  external : ∀ {s}, AtHeader c initial s →
    EncoderMap code c.bind.encoder c.bind.calls (encodeStart initial.pc l s)
      (l.encoder (selected i) 0) l.frame (packet i (material i)) (encoderLoan l code)

structure Checked (c : Context l i code) (initial s : State) (status : Address) : Prop where
  arrived : Arrived c initial s
  cur : Cursor initial (statusTarget status) s
  live : Live s l
  result : ∃ m, AtEncoder l i initial.mem m ∧ Dispatch l i m s.mem status

variable {c : Context l i code} {initial : State}

theorem encoder_segment (o : Origin c initial) (g : EncoderGrants c initial) (h : AtHeader c initial s) :
    ∃ t es status, Chain (Step c) (encoderBlocks l.isa) s es t ∧
      Recorded c initial (encodeLabels initial.pc l) es ∧ Checked c initial t status := by
  obtain ⟨_,prepared,same⟩ := h.ready
  obtain ⟨_,_,_,ptr,_⟩ :=
    prepare_encode o.v o.sep o.input prepared same h.args o.entry h.cur o.image
      h.live.work h.live.head h.live.peer h.live.sp (g.output h)
  have platform := map_encoder o.v o.sep o.a ptr h.cur.live (g.external h)
  obtain ⟨before,target,_,_,atCall,entry,tr,t,status,exec,restored,reg,_,dispatch,keep,pc,stack,active⟩ :=
    encode_call o.v o.sep o.input prepared same h.args o.entry h.cur o.image
      h.live.work h.live.head h.live.peer h.live.sp (g.output h) o.a
      (g.reads h) platform c.peer c.tick
  have first := o.body (n := 10) before rfl
  have step := Step.encode (c := c) entry exec
  have path := Chain.next first (Chain.single step)
  have fields := restored.2.2.2.2.trans (encodeStart_platform initial.pc l s)
  have permissions (q : Address) (hit : code q) : t.mem.perm q = s.mem.perm q := by
    rw [exec.text_permissions entry _root_.ARM64.discv5_copy.equal
      _root_.ARM64.discv5_store_be.equal q (.inl hit)]
    change (outputHeader initial.pc l.scratch.base s).mem.perm q = _
    simp only [outputHeader,put_perm,update_perm]
  have arrived : Arrived c initial t :=
    ⟨h.arrived.reach.extend path,h.arrived.resident.advance fields keep permissions⟩
  have live := encode_live h.live restored stack
  obtain ⟨last,cur,alive,result,unchanged⟩ := check_status live dispatch reg
    o.entry (arrived.cursor o pc active)
  have finish := o.body (n := 1) last rfl
  have endState := arrived.resident.unchanged (statusBranch_platform initial.pc t) unchanged
  rw [o.a]
  exact ⟨_,_,status,path.append (Chain.single finish),
    .cons (.body rfl) (.cons (.encode target step) (.cons (.body rfl) .nil)),
    ⟨arrived.reach.extend (Chain.single finish),endState⟩,cur,alive,_,atCall,result⟩

end Discv5.SendMessage.ARM64
