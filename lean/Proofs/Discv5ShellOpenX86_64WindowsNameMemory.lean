import Proofs.Discv5ShellOpenX86_64WindowsBind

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

def nameData (s : Cpu) (c : Exchange) (flags : Clobbers) (m : Mem) : Mem :=
  nativeMemory s flags .name m (c.name.patch ⟨(scratch s).address, (scratch s).length, 0⟩)

def NameMemory (s z : Cpu) (c : Exchange) (flags : Clobbers) : Prop :=
  ∃ m, z.mem = nameData s c flags m

theorem readName (e : Entry g ep s) (p : Path ep s c flags t v 77 n log)
    (fd : t.regs.r13 = (allocated c.replies).fd) :
    ∃ z, Path ep s c flags z v 82 (n+7) (log ++ [entryReceipt s ep c .name])
        (errorOf c.replies.name) ∧ z.regs.r13 = (allocated c.replies).fd ∧
      z.regs.rax.truncate 32 = (status c.replies.name).truncate 32 ∧ NameMemory s z c flags := by
  obtain ⟨u, len, regs, data⟩ := p.storeDword e 78 176 128 rfl
  have handle := len.move e 79 (.mov .q (.reg .rcx) (.reg .r13)) 3 .rcx _ rfl
    (moveRegister _ len.work.live _ _ _)
  have ptr := handle.move e 80 (lea .rdx .rsp 48) 5 .rdx _ rfl
    (moveAddress _ handle.work.live _ _ _ _)
  have count := ptr.move e 81 (lea .r8 .rsp 176) 8 .r8 _ rfl
    (moveAddress _ ptr.work.live _ _ _ _)
  have keep : u.regs.r13 = (allocated c.replies).fd := by rw [regs, fd]
  have args : arguments (Site.name.entered s (moved (moved (moved u .rcx u.regs.r13 3) .rdx (u.regs.rsp + 48#64) 5) .r8 (u.regs.rsp + 176#64) 8)) .name = request (scratch s) ep (allocated c.replies) .name := by
    change Call.name u.regs.r13 (u.regs.rsp + 48#64) (u.regs.rsp + 176#64)
      (((u.mem.writeSize .q (u.regs.rsp - 8) (pcAt s.rip 82)).readSize .d (u.regs.rsp + 176#64)).truncate 32) = _
    rw [keep, len.work.stack, pushedDword _ _ _ 176 (by decide), data]
    rfl
  refine ⟨_, Path.issue .name count e args, keep, Site.low .name, ?_⟩
  exact ⟨_, Site.memory .name count e args⟩


end Discv5.ShellOpen.X86_64.Windows
