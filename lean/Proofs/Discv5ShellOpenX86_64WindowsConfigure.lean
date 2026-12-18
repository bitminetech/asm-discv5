import Proofs.Discv5ShellOpenX86_64WindowsOption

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

def Binds (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Clobbers) : Prop :=
  ∀ u n log, Path ep s c flags u (started ep) 67 n log → n ≤ 63 →
    u.regs.r13 = (allocated c.replies).fd →
    Completes ep s c flags log (bindSocket .windows ep c.replies (allocated c.replies)) (bindOps c.replies)

theorem modeResult (e : Entry g ep s) (bind : Binds ep s c flags)
    (p : Path ep s c flags u (started ep) 60 n log) (bound : n ≤ 54)
    (fd : u.regs.r13 = (allocated c.replies).fd) :
    Completes ep s c flags log (setMode .windows ep c.replies (allocated c.replies)) (modeOps c.replies) := by
  obtain ⟨_, call, kept, raw⟩ := nonblockingCall e p fd
  cases reply : c.replies.nonblocking with
  | error err =>
    rw [reply] at raw call
    have fail := (call.test e 66).branch e 89 .ne 94 2 true rfl
      (by rw [Cc.eval, test_low, raw]; rfl)
      (by change (if failed c.replies.nonblocking then 89 else 67 : Nat) = 89; rw [reply]; rfl)
    simp only [modeOps, setMode, winsock, ↓reduceIte, reply]
    exact rollbackCall (op := .ioctl) (err := err) (by rw [pending, reply]; rfl) e fail kept (by omega)
  | ok val =>
    cases val
    rw [reply] at raw call
    have pass := (call.test e 66).branch e 67 .ne 94 2 false rfl
      (by rw [Cc.eval, test_low, raw]; rfl)
      (by change (if failed c.replies.nonblocking then 89 else 67 : Nat) = 67; rw [reply]; rfl)
    simp only [modeOps, setMode, winsock, ↓reduceIte, reply]
    exact continueCall (op := .ioctl) (by rw [pending, reply]; rfl) (bind _ _ _ pass (by omega) kept)

theorem familyResult (e : Entry g ep s) (bind : Binds ep s c flags)
    (p : Path ep s c flags u (started ep) (if family ep = 6 then 51 else 60) 43 log)
    (fd : u.regs.r13 = (allocated c.replies).fd) :
    Completes ep s c flags log (setFamily .windows ep c.replies (allocated c.replies)) (familyOps ep c.replies) := by
  by_cases ipv6 : family ep = 6
  · rw [if_pos ipv6] at p
    obtain ⟨_, call, kept, raw⟩ := optionCall e p fd
    cases reply : c.replies.dual with
    | error err =>
      rw [reply] at raw call
      have fail := (call.test e 59).branch e 89 .ne 130 6 true rfl
        (by rw [Cc.eval, test_low, raw]; rfl)
        (by change (if failed c.replies.dual then 89 else 60 : Nat) = 89; rw [reply]; rfl)
      simp only [familyOps, setFamily, ipv6, ↓reduceIte, reply]
      exact rollbackCall (op := .setOption) (err := err) (by rw [pending, reply]; rfl) e fail kept (by decide)
    | ok val =>
      cases val
      rw [reply] at raw call
      have pass := (call.test e 59).branch e 60 .ne 130 6 false rfl
        (by rw [Cc.eval, test_low, raw]; rfl)
        (by change (if failed c.replies.dual then 89 else 60 : Nat) = 60; rw [reply]; rfl)
      simp only [familyOps, setFamily, ipv6, ↓reduceIte, reply]
      exact continueCall (op := .setOption) (by rw [pending, reply]; rfl) (modeResult e bind pass (by decide) kept)
  · rw [if_neg ipv6] at p
    rw [setFamily, familyOps, if_neg ipv6, if_neg ipv6]
    exact modeResult e bind p (by decide) fd

end Discv5.ShellOpen.X86_64.Windows
