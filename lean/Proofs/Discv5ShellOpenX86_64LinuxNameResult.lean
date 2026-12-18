import Proofs.Discv5ShellOpenX86_64LinuxNameMemory

namespace Discv5.ShellOpen.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Linux

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Operation → Val} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)

variable {owner : Nat} {resources : ResourceState}

open Discv5.ShellReceive.X86_64.Linux (lea)

def ReadyEndpoint (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Operation → Val) : Prop :=
  Bound ep s c flags ∧ (∃ addr, c.replies.name = .ok addr) ∧
    ∃ u, Path ep s c flags u (initialized ep) 69 85 (throughName s ep c) ∧
      u.regs.r13 = (allocated c.replies).fd ∧ NameMemory s u c ∧
      u.regs.rdi = localBase s ∧ u.regs.rsi = s.regs.rdx + 24

theorem nameResult (e : Entry g ep s) (env : Available ep owner resources c)
    (ok : Bound ep s c flags) : Done ep s c flags ∨ ReadyEndpoint ep s c flags := by
  obtain ⟨_, p59, fd⟩ := ok.2.2
  obtain ⟨t, p65, handle, raw, mem⟩ := nameCall e p59 fd
  have p66 := p65.compare e 66 (-4095) 6 rfl
  have valid := env.ready.name
  cases reply : c.replies.name with
  | error code =>
    rw [reply] at valid
    simp only [returned, reply, result] at raw
    have p72 := p66.branch e 72 .ae 19 2 true rfl
      (by rw [comparedError, raw]; exact decide_eq_true (errorCase (err := code) valid).1)
      (by change (if failed c.replies.name then 72 else 67) = 72; rw [reply]; rfl)
    have exit := cleanup e p72 handle (errorWord code) raw (by decide)
    left
    obtain ⟨out, receipts⟩ := nameProjection ok
    unfold Done
    rw [out, receipts]
    simp only [inspectName, reply, rollback, winsock, dropStartup,
      Bool.false_eq_true, ↓reduceIte, issue, Bool.false_and]
    exact exit
  | ok addr =>
    simp only [returned, reply, result] at raw
    have p67 := p66.branch e 67 .ae 19 2 false rfl
      (by rw [comparedError, raw]; rfl)
      (by change (if failed c.replies.name then 72 else 67) = 67; rw [reply]; rfl)
    have p68 := p67.move e 68 (.mov .q (.reg .rdi) (.reg .rsp)) 3 .rdi _ rfl
      (moveRegister _ p67.work.live _ _ _)
    have p69 := p68.move e 69 (lea .rsi .r12 24) 5 .rsi _ rfl
      (moveAddress _ p68.work.live _ _ _ _)
    exact .inr ⟨ok, ⟨addr, reply⟩, _, p69, handle, mem, p65.work.stack,
      congrArg (· + 24) p65.work.event⟩

end Discv5.ShellOpen.X86_64.Linux
