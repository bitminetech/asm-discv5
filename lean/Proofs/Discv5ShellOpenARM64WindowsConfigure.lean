import Proofs.Discv5ShellOpenARM64WindowsDual

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt} {old : Option UInt32}

open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellEndpoint (Sockaddr)

open Discv5.ShellOpen.Linux (allocated)

variable {owner : Nat} {r : ResourceState}

open Discv5.ShellOpen.Linux (allocated)

def Completes (ep : UDPEndpoint) (s : State) (c : Environment) (effects : List Receipt)
    (plan : Plan) (ops : List Operation) : Prop :=
  Complete ep s c plan.output (effects ++ stream s ep c none ops) 220

theorem continueCall {plan : Plan} {ops : List Operation} {op : Operation}
    (success : pending c.replies op = none)
    (later : Completes ep s c (effects ++ [entryReceipt s ep c op]) plan ops) :
    Completes ep s c effects plan (op :: ops) := by
  unfold Completes stream at *
  rw [record, success]
  rw [List.append_assoc] at later
  exact later

theorem rollbackCall {err : UInt32} {op : Operation}
    (failed : pending c.replies op = some err) (e : Entry ep s)
    (run : Path s c s u (started ep) 90 n (effects ++ [entryReceipt s ep c op]) (some err))
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) (fit : n + 30 ≤ 220) :
    Completes ep s c effects (rollback .windows c.replies (allocated c.replies) err)
      (op :: rollbackOps c.replies) := by
  have closed := rollbackPath e run fd fit
  rw [List.append_assoc] at closed
  unfold Completes stream
  rw [record, failed]
  exact closed

def Binds (ep : UDPEndpoint) (s : State) (c : Environment) : Prop :=
  ∀ u n effects, Path s c s u (started ep) 69 n effects → n ≤ 83 →
    u.readReg64 (.gpr 22) = (allocated c.replies).fd →
    Completes ep s c effects (bindSocket .windows ep c.replies (allocated c.replies)) (bindOps c.replies)

theorem modeResult (e : Entry ep s) (bind : Binds ep s c)
    (p : Path s c s u (started ep) 61 n effects) (bound : n ≤ 71)
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) :
    Completes ep s c effects (setMode .windows ep c.replies (allocated c.replies)) (modeOps c.replies) := by
  obtain ⟨_, call, kept, raw⟩ := nonblockingCall e p fd
  cases reply : c.replies.nonblocking with
  | error err =>
    rw [reply] at raw call
    have fail := call.cbz e true 88 90 true (by decide +kernel)
      (by rw [raw]; rfl) (by decide)
      (by change failed c.replies.nonblocking = _; rw [reply]; rfl)
    simp only [modeOps, setMode, winsock, ↓reduceIte, reply]
    exact rollbackCall (op := .ioctl) (err := err) (by rw [pending, reply]; rfl) e fail kept (by omega)
  | ok val =>
    cases val
    rw [reply] at raw call
    have pass := call.cbz e true 88 69 false (by decide +kernel)
      (by rw [raw]; rfl) (by decide)
      (by change failed c.replies.nonblocking = _; rw [reply]; rfl)
    simp only [modeOps, setMode, winsock, ↓reduceIte, reply]
    exact continueCall (op := .ioctl) (by rw [pending, reply]; rfl) (bind _ _ _ pass (by omega) kept)

theorem familyResult (e : Entry ep s) (bind : Binds ep s c)
    (p : Path s c s u (started ep) (if family ep = 6 then 53 else 61) 59 effects)
    (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) :
    Completes ep s c effects (setFamily .windows ep c.replies (allocated c.replies)) (familyOps ep c.replies) := by
  by_cases ipv6 : family ep = 6
  · rw [if_pos ipv6] at p
    obtain ⟨_, call, kept, raw⟩ := optionCall e p fd
    cases reply : c.replies.dual with
    | error err =>
      rw [reply] at raw call
      have fail := call.cbz e true 120 90 true (by decide +kernel)
        (by rw [raw]; rfl) (by decide)
        (by change failed c.replies.dual = _; rw [reply]; rfl)
      simp only [familyOps, setFamily, ipv6, ↓reduceIte, reply]
      exact rollbackCall (op := .setOption) (err := err) (by rw [pending, reply]; rfl) e fail kept (by decide)
    | ok val =>
      cases val
      rw [reply] at raw call
      have pass := call.cbz e true 120 61 false (by decide +kernel)
        (by rw [raw]; rfl) (by decide)
        (by change failed c.replies.dual = _; rw [reply]; rfl)
      simp only [familyOps, setFamily, ipv6, ↓reduceIte, reply]
      exact continueCall (op := .setOption) (by rw [pending, reply]; rfl) (modeResult e bind pass (by decide) kept)
  · rw [if_neg ipv6] at p
    rw [setFamily, familyOps, if_neg ipv6, if_neg ipv6]
    exact modeResult e bind p (by decide) fd

end Discv5.ShellOpen.ARM64.Windows
