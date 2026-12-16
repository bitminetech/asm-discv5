import ImportedProofs.Discv5SendMessage.X86_64DrawSites

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open Discv5.Random.X86_64

variable {d : DrawSite} {base : Address} {next : Site} {child t : Cpu} {start : Word}

structure Resumed (l : Layout) (s t : Cpu) (base : Address) (next : Site) : Prop where
  pc : t.rip = sitePC base next
  running : t.ms = none
  live : Live t l
  slot : t.regs.r12 = s.regs.r12
  probe : t.regs.r12 = s.regs.r12

theorem resume_draw (call : DrawCall s child l d base next code)
    (a : l.isa = .x86_64) (abi : Random.X86_64.ABI child t) : Resumed l s t base next := by
  obtain ⟨live,pc,stack,reg⟩ := abi
  have top : t.regs.rsp = (spillsArea l).base := by
    change t.regs.rsp = child.regs.rsp + 8#64 at stack
    rw [stack,call.sp,← child_sp a]
    exact BitVec.sub_add_cancel _ _
  exact ⟨pc.trans call.link,live,⟨(reg 5).trans call.work,(reg 0).trans call.peer,
    (reg 1).trans call.endpoint,(reg 4).trans call.state,(reg 3).trans call.head,top⟩,
    (reg 2).trans call.slot,(reg 2).trans call.probe⟩

theorem execute_draw {sha disp g}
    (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .x86_64)
    (generator : Generator (byteView s.mem) l i start)
    (call : DrawCall s child l d base next code)
    (forward : s.flags.df = false) (canonicalRet : canonical (sitePC base next) = true)
    (platform : DrawPlatform (childPC base .random) sha disp g l code child) :
    (Random.X86_64.Entry (childPC base .random) sha disp child g ∧
      PacketEncode.Delegation (SendMessage.scope l code) (Random.X86_64.scope (childPC base .random) sha child)) ∧
    ∃ t events, Completed (childPC base .random) sha disp g child t events ∧
      Random.X86_64.ABI child t ∧ Resumed l s t base next ∧
      DrawEffect l i code (byteView s.mem) (byteView t.mem) d start ∧
      Preserved l code (byteView s.mem) (byteView t.mem) := by
  have keep := (call_stack v sep call.memory).1
  have gen := generator_preserved v generator keep.state
  have entry := draw_entry v sep a call.pc call.running (call.forward.trans forward) call.arg call.sp
    call.dest (by rw [call.link]; exact canonicalRet) platform
  obtain ⟨t,events,run,effect,abi⟩ :=
    invoke_draw (code := code) v a gen call.arg call.sp call.dest entry.1
  have combined := effect.prepend v call.memory
  exact ⟨entry,t,events,run,abi,resume_draw call a abi,combined,combined.preserves v sep⟩

end Discv5.SendMessage.X86_64
