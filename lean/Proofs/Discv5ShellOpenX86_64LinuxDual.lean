import Proofs.Discv5ShellOpenX86_64LinuxOption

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

def prefixOps (ep : UDPEndpoint) : List Operation :=
  if family ep = 6 then [.socket, .setOption] else [.socket]

def beforeBind (s : Cpu) (ep : UDPEndpoint) (c : Exchange) : List Receipt :=
  (prefixOps ep).map (record s ep c)

def Configured (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Operation → Val) : Prop :=
  (∃ h, c.replies.socket = .ok h) ∧ (family ep = 6 → c.replies.dual = .ok ()) ∧
    ∃ u, Path ep s c flags u (initialized ep) 48 38 (beforeBind s ep c) ∧
      u.regs.r13 = (allocated c.replies).fd

theorem dualResult (e : Entry g ep s) (env : Available ep owner resources c)
    {h : Socket} (got : c.replies.socket = .ok h) (ipv6 : family ep = 6)
    (p : Path ep s c flags t (initialized ep) 38 28 [record s ep c .socket])
    (fd : t.regs.r13 = (allocated c.replies).fd) :
    Done ep s c flags ∨ Configured ep s c flags := by
  obtain ⟨u, p46, handle, raw⟩ := optionCall e p fd
  have p47 := p46.compare e 47 (-4095) 6 rfl
  have valid := env.ready.dual
  cases reply : c.replies.dual with
  | error code =>
    rw [reply] at valid
    simp only [returned, reply, result] at raw
    have p72 := p47.branch e 72 .ae 98 2 true rfl
      (by rw [comparedError, raw]; exact decide_eq_true (errorCase (err := code) valid).1)
      (by change (if failed c.replies.dual then 72 else 48) = 72; rw [reply]; rfl)
    have exit := cleanup e p72 handle (errorWord code) raw (by decide)
    left
    unfold Done nativeTrace schedule reference
    simp only [got, afterAcquire, ipv6, reply, winsock, darwin, Bool.false_eq_true, ↓reduceIte,
      acquire, setFamily, rollback, dropStartup, issue, Bool.false_and]
    exact exit
  | ok val =>
    cases val
    simp only [returned, reply, result] at raw
    have p48 := p47.branch e 48 .ae 98 2 false rfl
      (by rw [comparedError, raw]; rfl)
      (by change (if failed c.replies.dual then 72 else 48) = 48; rw [reply]; rfl)
    have logs : beforeBind s ep c = [record s ep c .socket, record s ep c .setOption] := by
      unfold beforeBind prefixOps
      rw [if_pos ipv6]; rfl
    rw [show [record s ep c .socket] ++ [record s ep c .setOption] = beforeBind s ep c from logs.symm] at p48
    exact .inr ⟨⟨h, got⟩, fun _ => reply, _, p48, handle⟩

theorem configure (e : Entry g ep s) (env : Available ep owner resources c) (flags : Operation → Val) :
    Done ep s c flags ∨ Configured ep s c flags := by
  cases got : c.replies.socket with
  | error err => exact .inl (denied e env got flags)
  | ok sock =>
    obtain ⟨_, p36, handle⟩ := acquired e env got flags
    obtain ⟨mid, p, fd⟩ := familyBranch e p36
    by_cases ipv6 : family ep = 6
    · rw [if_pos ipv6] at p
      exact dualResult e env got ipv6 p (fd.trans handle)
    · rw [if_neg ipv6] at p
      refine .inr ⟨⟨sock, got⟩, fun yes => (ipv6 yes).elim, mid, ?_, fd.trans handle⟩
      unfold beforeBind prefixOps
      rw [if_neg ipv6]
      exact p.weaken (by decide)

theorem configuredResult (config : Configured ep s c flags) :
    (reference .linux ep c.replies).output =
      (bindSocket .linux ep c.replies (allocated c.replies)).output ∧
    nativeTrace amd64 (scratch s) ep c = beforeBind s ep c ++
      (.bind :: afterBind c.replies : List Operation).map (record s ep c) := by
  obtain ⟨⟨h, got⟩, dual, _⟩ := config
  unfold reference nativeTrace beforeBind schedule record
  by_cases v6 : family ep = 6
  · simp only [winsock, darwin, Bool.false_eq_true, ↓reduceIte, got, acquire, issue, setFamily, v6,
      dual v6, setMode, allocated, afterAcquire, prefixOps, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, and_self]
  · simp only [winsock, darwin, Bool.false_eq_true, ↓reduceIte, got, acquire, issue, setFamily, v6,
      setMode, allocated, afterAcquire, prefixOps, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, and_self]

def throughBind (s : Cpu) (ep : UDPEndpoint) (c : Exchange) :=
  beforeBind s ep c ++ [record s ep c .bind]

end Discv5.ShellOpen.X86_64.Linux
