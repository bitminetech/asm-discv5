import ImportedProofs.Discv5SendMessage.X86_64Loader

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


structure EncoderGrants (c : Context l i code) (initial : Cpu) : Prop where
  reads : ∀ {s}, AtHeader c initial s → ReadAccess (encodeStart initial.rip l s) l
  external : ∀ {s}, AtHeader c initial s →
    EncoderMap code c.bind.encoder c.bind.calls c.bind.copy c.bind.auth (encodeStart initial.rip l s)
      (l.encoder (selected i) 0) l.frame (packet i (material i)) (encoderLoan l code)

structure Checked (c : Context l i code) (initial s : Cpu) (status : Address) : Prop where
  arrived : Arrived c initial s
  cur : Cursor initial (statusTarget status) s
  live : Live s l
  result : ∃ m, AtEncoder l i (byteView initial.mem) m ∧ Dispatch l i m (byteView s.mem) status

variable {c : Context l i code} {initial : Cpu}

theorem encoder_segment (o : Origin c initial) (g : EncoderGrants c initial) (h : AtHeader c initial s) :
    ∃ t es status, Chain (Step c) (encoderBlocks l.isa) s es t ∧
      Recorded c initial (encodeLabels initial.rip l) es ∧ Checked c initial t status := by
  obtain ⟨_,prepared,same⟩ := h.ready
  obtain ⟨_,_,returnSite,ptr,_⟩ :=
    prepare_encode o.v o.sep o.input prepared same h.args o.entry h.cur o.image
      h.live.work h.live.head h.live.peer h.live.sp o.a (o.canonical .encode)
  have platform := map_encoder o.v o.sep o.a ptr h.cur.live
    (returnSite ▸ o.returns 74) (g.external h)
  obtain ⟨before,target,_,_,atCall,entry,tr,t,status,exec,restored,reg,_,dispatch,keep,pc,stack,active⟩ :=
    encode_call o.v o.sep o.input prepared same h.args o.entry h.cur o.image
      h.live.work h.live.head h.live.peer h.live.sp o.a (o.canonical .encode)
      (g.reads h) platform c.peer c.tick
  have first := o.body (n := 9) before rfl
  have step := Step.encode (c := c) entry exec
  have path := Chain.next first (Chain.single step)
  have fields := restored.2.2.2.2.trans (encodeStart_platform initial.rip l s)
  have arrived : Arrived c initial t :=
    ⟨h.arrived.reach.extend path,h.arrived.resident.advance fields keep⟩
  have live := encode_live h.live restored stack
  obtain ⟨last,cur,alive,result,unchanged⟩ := check_status live dispatch reg
    o.entry (arrived.cursor o pc active) (o.returns 79)
  have finish := o.body (n := 2) last rfl
  have endState := arrived.resident.unchanged (statusBranch_platform initial.rip t) unchanged
  rw [o.a]
  exact ⟨_,_,status,path.append (Chain.single finish),
    .cons (.body (congrArg (fun ptr => outputHeaderTrace initial.rip l.scratch.base ++
      encodeTrace initial.rip ptr) h.live.sp.symm)) (.cons (.encode target step) (.cons (.body rfl) .nil)),
    ⟨arrived.reach.extend (Chain.single finish),endState⟩,cur,alive,_,atCall,result⟩

end Discv5.SendMessage.X86_64
