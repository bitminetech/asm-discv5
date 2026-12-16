import ImportedProofs.Discv5SendMessage.X86_64Search

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open Discv5.SessionFind.X86_64
variable {base : Address} {child : Cpu} {r : Arm64.Memory}

theorem execute_find {g} (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .x86_64)
    (input : Inputs r l i) (f : Front l i r (byteView s.mem))
    (call : FieldCall s child l .find base 25 code)
    (args : FindArgs child l)
    (df : s.flags.df = false) (host : FindHost l code g child) :
    SessionFind.X86_64.Entry g child ∧
    ∃ t trace, SessionFind.X86_64.Completed child t trace ∧
      trace.length ≤ 155414 ∧
      (∀ e ∈ trace, SessionFind.X86_64.Granted g child e) ∧
      PacketEncode.X86_64.fixedRegs t = PacketEncode.X86_64.fixedRegs child ∧
      Resumed l s t base 25 ∧
      t.regs.rax = chosen l i ∧
      Front l i r (byteView t.mem) ∧ Preserved l code (byteView s.mem) (byteView t.mem) := by
  obtain ⟨stable,kept⟩ := call_stack v sep call.memory
  have front := f.extend v stable
  have data := front.lookup v input
  have entry := find_entry v sep a call args data df host
  obtain ⟨work,idReg,ep,_⟩ := find_shape v data args
  obtain ⟨t,trace,run,bound,value,abi,grants,frame⟩ := invoke_find data work idReg ep entry
  have ptr := call.sp
  have inside := find_stack v a ptr
  have effect : Changes (scope l code).protected (byteView child.mem) (byteView t.mem) l.frame.stack.Contains := by
    intro q _ outside
    exact frame q (fun h => outside (inside q h))
  obtain ⟨after,stay⟩ := call_stack v sep effect
  have platform : PacketEncode.X86_64.fixedRegs t = PacketEncode.X86_64.fixedRegs child := by
    obtain ⟨_,_,_,_,_,_,_,_,_,df,xmm,mmx,csr,fs,gs,_⟩ := abi
    exact Prod.ext fs (Prod.ext gs (Prod.ext xmm (Prod.ext csr (Prod.ext mmx df))))
  refine ⟨entry,t,trace,run,bound,grants,platform,?_,value,front.extend v after,kept.trans stay⟩
  obtain ⟨pc,sp,bx,bp,r12,r13,r14,r15,ms,_⟩ := abi
  have top : t.regs.rsp = (spillsArea l).base := by
    rw [sp,call.sp,← child_sp a]
    exact BitVec.sub_add_cancel _ _
  exact ⟨pc.trans call.link,ms.trans call.running,⟨r15.trans call.work,bx.trans call.peer,
    bp.trans call.endpoint,r14.trans call.state,r13.trans call.head,top⟩,
    r12.trans call.slot,r12.trans call.probe⟩

end Discv5.SendMessage.X86_64
