import Proofs.Discv5ShellOpenX86_64LinuxErrors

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

theorem socketCall (e : Entry g ep s) (c : Exchange) (flags : Operation → Val) :
    ∃ t, Path ep s c flags t (initialized ep) 33 23 [record s ep c .socket] ∧
      t.regs.rax = returned c.replies .socket := by
  obtain ⟨_, p, args⟩ := socketArgs e c flags
  exact ⟨_, p.trap e .socket 33 args, rfl⟩

theorem denied (e : Entry g ep s) (env : Available ep owner resources c)
    {code : UInt32} (reply : c.replies.socket = .error code) (flags : Operation → Val) :
    Done ep s c flags := by
  obtain ⟨t, p33, raw⟩ := socketCall e c flags
  have valid := env.ready.socket
  rw [reply] at valid
  simp only [returned, reply, result] at raw
  have p34 := p33.compare e 34 (-4095) 6 rfl
  have p78 := p34.branch e 78 .ae 179 6 true rfl
    (by rw [comparedError, raw]; exact decide_eq_true (errorCase (err := code) valid).1)
    (by change (if failed c.replies.socket then 78 else 35) = 78; rw [reply]; rfl)
  have p79 := p78.move e 79 (.mov .q (.reg .r14) (.reg .rax)) 3 .r14 _ rfl
    (moveRegister _ p78.work.live _ _ _)
  have p80 := negateError p79 e 80
  have completed := report e p80 (errorWord code)
    (by change -t.regs.rax = _; rw [raw, BitVec.neg_neg]) (by decide)
  unfold Done nativeTrace schedule reference
  simp only [reply, winsock, darwin, Bool.false_eq_true, ↓reduceIte, acquire, dropStartup, issue]
  exact completed

theorem acquired (e : Entry g ep s) (env : Available ep owner resources c)
    {h : Socket} (reply : c.replies.socket = .ok h) (flags : Operation → Val) :
    ∃ t, Path ep s c flags t (initialized ep) 36 26 [record s ep c .socket] ∧
      t.regs.r13 = (allocated c.replies).fd := by
  obtain ⟨t, p33, raw⟩ := socketCall e c flags
  have valid := env.ready.socket
  rw [reply] at valid
  simp only [returned, reply, result] at raw
  have ok : ¬(-4095#64) ≤ h.fd := Nat.not_le_of_lt (descriptorCase (h := h) (r := resources) valid)
  have p34 := p33.compare e 34 (-4095) 6 rfl
  have p35 := p34.branch e 35 .ae 179 6 false rfl
    (by rw [comparedError, raw]; exact decide_eq_false ok)
    (by change (if failed c.replies.socket then 78 else 35) = 35; rw [reply]; rfl)
  have p36 := p35.move e 36 (.mov .q (.reg .r13) (.reg .rax)) 3 .r13 _ rfl
    (moveRegister _ p35.work.live _ _ _)
  refine ⟨_, p36, ?_⟩
  change t.regs.rax = _
  rw [raw, allocated, reply]

end Discv5.ShellOpen.X86_64.Linux
