import ImportedProofs.Discv5SendMessage.RISCV64Loader

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


structure EncoderGrants (c : Context p l i code) (initial : Machine) : Prop where
  output : ∀ {s}, AtHeader c initial s → HeaderAccess p c.base (link initial) l.output.base s
  span : ∀ j < 3, Mapping p (scope l code).protected (l.output.base+BitVec.ofNat 64 (8*j))
  region : ∀ {s}, AtHeader c initial s →
    let h := outputHeader p c.base l.scratch.base s
    ∀ t, Kept h t → t.mem = h.mem → Ready p t c.base (link initial)
  reads : ∀ {s}, AtHeader c initial s → ReadAccess p (encodeStart p c.base l i s) l
  distinct : ∀ x y, (scope l code).protected x → privateArea l y → p.physical x = p.physical y → x = y
  external : ∀ {s}, AtHeader c initial s →
    EncoderMap code c.bind.encoder p (childPC c.base .encode) (encodeStart p c.base l i s)
      (l.encoder (selected i) 0) l.frame (packet i (material i)) (encoderLoan l code)

structure Checked (c : Context p l i code) (initial s : Machine) (status : Address) : Prop where
  arrived : Arrived c initial s
  cur : s.regs.get? .PC = some (sitePC c.base (statusTarget status))
  live : Live s l
  result : ∃ m, AtEncoder l i (ramView p initial) m ∧ Dispatch l i m (ramView p s) status

variable {c : Context p l i code} {initial : Machine}

theorem encoder_segment (o : Origin c initial) (g : EncoderGrants c initial) (h : AtHeader c initial s) :
    ∃ t es status, Chain (Step c) (encoderBlocks l.isa) s es t ∧
      Recorded c initial (encodeLabels c.base l) es ∧ Checked c initial t status := by
  obtain ⟨_,prepared,same⟩ := h.ready
  obtain ⟨_,pcAtCall,_,ptr,_⟩ :=
    prepare_encode o.v o.sep o.input prepared same h.args (g.output h) g.span h.cur
      h.live.work h.live.head h.live.peer h.live.sp (g.region h) (o.align .encode)
  have reg : (encodeStart p c.base l i s).regs.get? .x2 = some l.childSP := by
    have keep := header_keep p c.base l.scratch.base s
    unfold encodeStart sendEncode called
    repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact (keep .x2 (by decide) (by decide) (by decide) (by decide)).trans h.live.sp
  have platform := map_encoder o.v o.sep o.a ptr pcAtCall reg g.distinct (g.external h)
  obtain ⟨before,_,target,sp,atCall,entry,tr,t,status,exec,restored,reg,_,dispatch,keep,pc,_⟩ :=
    encode_call o.v o.sep o.input prepared same h.args (g.output h) g.span h.cur
      h.live.work h.live.head h.live.peer h.live.sp (g.region h) (o.align .encode) o.a
      (g.reads h) platform c.peer c.tick
  have first := o.body (n := 13) before rfl
  have step := Step.encode (c := c) entry exec
  have path := Chain.next first (Chain.single step)
  have fields := restored.2.2.2.trans (encodeStart_platform p c.base l i s)
  obtain ⟨_,other,runOther,native,_⟩ := entry.run_ambient _root_.RISCV64.discv5_copy.equal
    _root_.RISCV64.discv5_store_be.equal c.peer c.tick
  have sameOut := exec.unique runOther
  subst other
  have arrived : Arrived c initial t :=
    ⟨h.arrived.reach.extend path,h.arrived.resident.advance fields keep
      (fun ram => (encodeStart_ambient _ _ _ _ _ ram).trans native)⟩
  have sp' := restored.2.1.trans (platform.entry.stackReg.trans (congrArg some sp))
  have live := encode_live h.live restored sp'
  obtain ⟨last,cur,alive,result,unchanged⟩ := check_status live dispatch reg
    (arrived.region o) pc
  have finish := o.body (n := 1) last rfl
  have endState := arrived.resident.unchanged (statusBranch_platform c.base status t) unchanged
    (statusBranch_ambient _ _ _)
  rw [o.a]
  exact ⟨_,_,status,path.append (Chain.single finish),
    .cons (.body rfl) (.cons (.encode target step) (.cons (.body rfl) .nil)),
    ⟨arrived.reach.extend (Chain.single finish),endState⟩,cur,alive,_,atCall,result⟩

end Discv5.SendMessage.RISCV64
