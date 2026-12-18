import Proofs.Discv5ShellOpenX86_64LinuxSockaddr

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

theorem bindCall (e : Entry g ep s) (p52 : Path ep s c flags t v 52 n log)
    (dest : Destination s t ep) (fd : t.regs.r13 = (allocated c.replies).fd) :
    ∃ u, Path ep s c flags u v 57 (n+5) (log ++ [record s ep c .bind]) ∧
      u.regs.r13 = (allocated c.replies).fd ∧ u.regs.rax = returned c.replies .bind := by
  have p53 := p52.move e 53 (.mov .q (.reg .rdx) (.reg .rax)) 3 .rdx _ rfl
    (moveRegister _ p52.work.live _ _ _)
  have p54 := p53.move e 54 (.mov .q (.reg .rdi) (.reg .r13)) 3 .rdi _ rfl
    (moveRegister _ p53.work.live _ _ _)
  have p55 := p54.move e 55 (.mov .q (.reg .rsi) (.reg .rsp)) 3 .rsi _ rfl
    (moveRegister _ p54.work.live _ _ _)
  have p56 := p55.move e 56 (.mov .d (.reg .rax) (.imm 49)) 5 .rax 49 rfl
    (moveImmediate _ p55.work.live _ _ _ rfl)
  refine ⟨_, p56.trap e .bind 57 ?_, fd, rfl⟩
  change Call.bind 49 t.regs.r13 t.regs.rsp t.regs.rax
    ((List.range t.regs.rax.toNat).map fun i =>
      UInt8.ofBitVec (t.mem.read (t.regs.rsp + BitVec.ofNat 64 i))) = _
  have size : (bindBytes .linux ep).length ≤ 28 := by rw [bindExtent]; split <;> decide
  rw [fd, dest.1, p52.work.stack, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), dest.2]
  rfl

def Bound (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Operation → Val) : Prop :=
  Configured ep s c flags ∧ c.replies.bind = .ok () ∧
    ∃ u, Path ep s c flags u (initialized ep) 59 75 (throughBind s ep c) ∧
      u.regs.r13 = (allocated c.replies).fd

theorem boundOrFailed (e : Entry g ep s) (env : Available ep owner resources c)
    (config : Configured ep s c flags) : Done ep s c flags ∨ Bound ep s c flags := by
  obtain ⟨_, p48, fd⟩ := config.2.2
  obtain ⟨_, p51, src, tag, dst, same⟩ := prepareSockaddr p48 e
  obtain ⟨_, p52, payload, preserved⟩ := runSockaddr e p51 src tag dst
  obtain ⟨u, p57, handle, raw⟩ := bindCall e p52 payload (preserved.trans (same.trans fd))
  have p58 := p57.compare e 58 (-4095) 6 rfl
  have valid := env.ready.bind
  cases reply : c.replies.bind with
  | error code =>
    rw [reply] at valid
    simp only [returned, reply, result] at raw
    have p72 := p58.branch e 72 .ae 59 2 true rfl
      (by rw [comparedError, raw]; exact decide_eq_true (errorCase (err := code) valid).1)
      (by change (if failed c.replies.bind then 72 else 59) = 72; rw [reply]; rfl)
    have exit := cleanup e p72 handle (errorWord code) raw (by decide)
    left
    obtain ⟨out, receiptEq⟩ := configuredResult config
    unfold Done
    rw [out, receiptEq]
    simp only [bindSocket, reply, afterBind, rollback, winsock, dropStartup,
      Bool.false_eq_true, ↓reduceIte, issue, Bool.false_and, List.map_cons, List.map_nil]
    rw [List.append_assoc] at exit
    exact exit
  | ok val =>
    cases val
    simp only [returned, reply, result] at raw
    have p59 := p58.branch e 59 .ae 59 2 false rfl
      (by rw [comparedError, raw]; rfl)
      (by change (if failed c.replies.bind then 72 else 59) = 59; rw [reply]; rfl)
    exact .inr ⟨config, reply, _, p59, handle⟩

end Discv5.ShellOpen.X86_64.Linux
