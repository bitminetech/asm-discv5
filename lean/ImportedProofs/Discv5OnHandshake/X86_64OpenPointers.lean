import ImportedProofs.Discv5OnHandshake.X86_64Launch
import ImportedProofs.Discv5OnHandshake.OpenBuffers
import ImportedProofs.Discv5MessageDecrypt.X86_64.Layout

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)

theorem decrypt_args {s : Cpu} {l : Layout} {q : Pointers}
    (work : q.work = l.scratch.base)
    (a : Arguments q s .openMessage) :
    s.regs.rdi = (decodedHeader l).base ∧
    s.regs.rsi = (keyArea l).base ∧
    s.regs.rdx = (inbound l).base ∧
    s.regs.rcx = l.plaintext.base := by
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true] at a
  rw [work] at a
  exact a

end Discv5.OnHandshake.X86_64
