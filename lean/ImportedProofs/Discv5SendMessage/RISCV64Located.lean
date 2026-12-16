import ImportedProofs.Discv5SendMessage.RISCV64Search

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

open Discv5.SessionFind.RISCV64
variable {base : Address} {child : Machine} {r : Arm64.Memory}

theorem execute_find (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .riscv64)
    (input : Inputs r l i) (f : Front l i r (ramView p s))
    (call : FieldCall p s child l .find base 32 code)
    (args : FindArgs child l)
    (host : FindHost l code p (childPC base .find) child) :
    SessionFind.RISCV64.Entry p child (childPC base .find) ∧
    ∃ t trace, SessionFind.RISCV64.Completed (childPC base .find) child t trace ∧
      trace.length ≤ 153382 ∧
      (∀ e ∈ trace, SessionFind.RISCV64.Granted p child (childPC base .find) e) ∧
      PacketEncode.RISCV64.fixedRegs t = PacketEncode.RISCV64.fixedRegs child ∧
      Resumed l s t base 32 ∧
      t.regs.get? .x10 = some (chosen l i) ∧
      Front l i r (ramView p t) ∧ Preserved l code (ramView p s) (ramView p t) := by
  obtain ⟨stable,kept⟩ := call_stack v sep call.memory
  have front := f.extend v stable
  have data := front.lookup v input
  have entry := find_entry v sep a call args data host
  obtain ⟨work,idReg,ep,_⟩ := find_shape v data args
  obtain ⟨t,trace,run,bound,value,abi,grants,frame⟩ := invoke_find data work idReg ep entry
  have ptr : SessionFind.RISCV64.stackPointer child = l.childSP := by
    unfold SessionFind.RISCV64.stackPointer
    rw [call.sp]
    rfl
  have ret : link child = sitePC base 32 := by unfold link; rw [call.link]; rfl
  have inside := find_stack v a ptr
  have effect : Changes (scope l code).protected (ramView p child) (ramView p t) l.frame.stack.Contains := by
    intro q held outside
    apply congrArg (fun b => Option.getD b 0) (frame (p.physical q) ?_)
    rintro ⟨addr,h,eq⟩
    have sub := inside addr h
    have same := host.unique q addr held ((Layout.frame_stack v).2 addr sub) eq
    exact outside (same.symm ▸ sub)
  obtain ⟨after,stay⟩ := call_stack v sep effect
  have platform : PacketEncode.RISCV64.fixedRegs t = PacketEncode.RISCV64.fixedRegs child :=
    Prod.ext (abi.2.2.2.registers .x3 (by decide)) (abi.2.2.2.registers .x4 (by decide))
  refine ⟨entry,t,trace,run,bound,grants,platform,?_,value,front.extend v after,kept.trans stay⟩
  obtain ⟨pc,sp,reg,_⟩ := abi
  exact ⟨pc.trans (congrArg some ret),⟨(reg 11 (by decide)).trans call.work,
    (reg 2 (by decide)).trans call.peer,(reg 3 (by decide)).trans call.endpoint,
    (reg 6 (by decide)).trans call.state,(reg 5 (by decide)).trans call.head,sp.trans call.sp⟩,
    (reg 4 (by decide)).trans call.slot,(reg 7 (by decide)).trans call.probe⟩

end Discv5.SendMessage.RISCV64
