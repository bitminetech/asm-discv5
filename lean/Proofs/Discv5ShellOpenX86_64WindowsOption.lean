import Proofs.Discv5ShellOpenX86_64WindowsArguments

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

theorem optionCall (e : Entry g ep s) (p : Path ep s c flags t v 51 n log)
    (fd : t.regs.r13 = (allocated c.replies).fd) :
    ∃ u, Path ep s c flags u v 58 (n+9) (log ++ [entryReceipt s ep c .setOption])
        (errorOf c.replies.dual) ∧ u.regs.r13 = (allocated c.replies).fd ∧
      u.regs.rax.truncate 32 = (status c.replies.dual).truncate 32 := by
  obtain ⟨u, p52, regs, data⟩ := p.storeDword e 52 180 0 rfl
  have p53 := p52.move e 53 (.mov .q (.reg .rcx) (.reg .r13)) 3 .rcx _ rfl
    (moveRegister _ p52.work.live _ _ _)
  have p54 := p53.move e 54 (.mov .d (.reg .rdx) (.imm 41)) 5 .rdx 41 rfl
    (moveImmediate _ p53.work.live _ _ _ rfl)
  have p55 := p54.move e 55 (.mov .d (.reg .r8) (.imm 27)) 6 .r8 27 rfl
    (moveImmediate _ p54.work.live _ _ _ rfl)
  have p56 := p55.move e 56 (lea .r9 .rsp 180) 8 .r9 _ rfl
    (moveAddress _ p55.work.live _ _ _ _)
  have p57 := fifth p56 e
  have handle : u.regs.r13 = (allocated c.replies).fd := by rw [regs, fd]
  refine ⟨_, Path.issue .setOption p57 e ?_, handle, Site.low .setOption⟩
  let base := localBase s
  let m := u.mem.writeSize .q (base + 32#64) 4
  let mem := m.writeSize .q (u.regs.rsp - 8) (pcAt s.rip 58)
  change Call.setOption u.regs.r13 41 27 (u.regs.rsp + 180#64)
    ((mem.readSize .d (u.regs.rsp - 8 + 40)).truncate 32)
    ((mem.readSize .d (u.regs.rsp + 180#64)).truncate 32) = _
  unfold mem m base
  rw [handle, p52.work.stack, show localBase s - 8 + 40 = localBase s + 32#64 by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
    pushedDword _ _ _ 32 (by decide), pushedDword _ _ _ 180 (by decide),
    optionWord, storedLow, data]
  rfl

theorem fionbio (t : Cpu) (live : t.ms = none) :
    step ⟨.mov .d (.reg .rdx) (.imm 0xffffffff8004667e), 5⟩ t = moved t .rdx 0x8004667e 5 := by
  have word : Value.trunc .d (Value.trunc .d 0xffffffff8004667e) = 0x8004667e := by decide +kernel
  simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    wellFormed2, Operand.isMem, Cpu.writeOperand, Cpu.readOperand, moved, Cpu.setReg, Value.writeView]
  rw [word]
  rfl

theorem nonblockingCall (e : Entry g ep s) (p : Path ep s c flags t v 60 n log)
    (fd : t.regs.r13 = (allocated c.replies).fd) :
    ∃ u, Path ep s c flags u v 65 (n+7) (log ++ [entryReceipt s ep c .ioctl])
        (errorOf c.replies.nonblocking) ∧ u.regs.r13 = (allocated c.replies).fd ∧
      u.regs.rax.truncate 32 = (status c.replies.nonblocking).truncate 32 := by
  obtain ⟨u, p61, regs, data⟩ := p.storeDword e 61 180 1 rfl
  have p62 := p61.move e 62 (.mov .q (.reg .rcx) (.reg .r13)) 3 .rcx _ rfl
    (moveRegister _ p61.work.live _ _ _)
  have p63 := p62.move e 63 (.mov .d (.reg .rdx) (.imm 0xffffffff8004667e)) 5 .rdx 0x8004667e rfl
    (fionbio _ p62.work.live)
  have p64 := p63.move e 64 (lea .r8 .rsp 180) 8 .r8 _ rfl
    (moveAddress _ p63.work.live _ _ _ _)
  have handle : u.regs.r13 = (allocated c.replies).fd := by rw [regs, fd]
  refine ⟨_, Path.issue .ioctl p64 e ?_, handle, Site.low .ioctl⟩
  change Call.ioctl u.regs.r13 0x8004667e (u.regs.rsp + 180#64)
    (((u.mem.writeSize .q (u.regs.rsp - 8) (pcAt s.rip 65)).readSize .d (u.regs.rsp + 180#64)).truncate 32) = _
  rw [handle, p61.work.stack, pushedDword _ _ _ 180 (by decide), data]
  rfl

end Discv5.ShellOpen.X86_64.Windows
