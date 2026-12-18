import Proofs.Discv5ShellOpenX86_64WindowsEndpoint

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellOpen.Linux (allocated)

open Discv5.ShellClose.Windows (ResourceState cleanupOutcome)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellReceive.X86_64.Linux (lea load store)
variable {owner : Nat} {r : ResourceState} {old : Option UInt32}

set_option maxRecDepth 5000

open Discv5.ShellEndpoint (Sockaddr)

theorem publish (e : Entry g ep s) (p : Path ep s c flags t (started ep) 84 n log)
    (fit : n ≤ 132) (fd : t.regs.r13 = (allocated c.replies).fd)
    (bytes : NameBytes s c flags) (mem : NameMemory s t c flags) {addr : Sockaddr}
    (valid : LocalAddress ep addr) (reply : c.replies.name = .ok addr) :
    Completes ep s c flags log (inspectName .windows c.replies (allocated c.replies)) [] := by
  have src := p.move e 85 (lea .rdi .rsp 48) 5 .rdi _ rfl
    (moveAddress _ p.work.live _ _ _ _)
  have dst := src.move e 86 (lea .rsi .r12 24) 5 .rsi _ rfl
    (moveAddress _ src.work.live _ _ _ _)
  obtain ⟨u, result, keep⟩ := runEndpoint e dst mem (congrArg (· + 48#64) p.work.stack)
    (congrArg (· + 24#64) p.work.event) bytes valid reply
  have save := result.storeCell e 88 .fd .rbp 0 (.reg .r13) 4 (allocated c.replies).fd rfl rfl rfl
    (by change u.regs.r13 &&& BitVec.allOnes 64 = _; rw [BitVec.and_allOnes, keep]; exact fd)
    (congrArg (· + _) result.work.ctx) rfl rfl rfl rfl rfl rfl
  have done := save.jump e 107 72 2
  have view : putCell (withEndpoint ep (Discv5.ShellEndpoint.reference addr).2)
      .fd (allocated c.replies).fd = resultView ep (inspectName .windows c.replies (allocated c.replies)).output := by
    unfold inspectName
    rw [reply]
    funext i
    cases i <;> rfl
  rw [view] at done
  unfold Completes stream
  rw [record, List.append_nil]
  exact ⟨_, done.weaken (by omega)⟩


end Discv5.ShellOpen.X86_64.Windows
