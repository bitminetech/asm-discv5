import Proofs.Discv5ShellOpenARM64WindowsPublish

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


theorem nameResult (e : Entry ep s) (env : Ready .windows ep owner r c.replies)
    (bytes : NameBytes s c) (p : Path s c s u (started ep) 78 n effects)
    (fit : n ≤ 120) (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd) :
    Completes ep s c effects (inspectName .windows c.replies (allocated c.replies))
      (.name :: match c.replies.name with | .error _ => rollbackOps c.replies | .ok _ => []) := by
  obtain ⟨_, call, kept, raw, mem⟩ := readName e p fd
  cases reply : c.replies.name with
  | error err =>
    rw [reply] at raw call
    have fail := call.cbz e true 24 90 true (by decide +kernel)
      (by rw [raw]; rfl) (by decide)
      (by change failed c.replies.name = _; rw [reply]; rfl)
    simp only [inspectName, reply]
    exact rollbackCall (op := .name) (err := err) (by rw [pending, reply]; rfl) e fail kept (by omega)
  | ok addr =>
    rw [reply] at raw call
    have pass := call.cbz e true 24 85 false (by decide +kernel)
      (by rw [raw]; rfl) (by decide)
      (by change failed c.replies.name = _; rw [reply]; rfl)
    have valid := env.name
    rw [reply] at valid
    exact continueCall (op := .name) (by rw [pending, reply]; rfl)
      (publish e pass (by omega) kept bytes mem valid reply)

theorem bindResult (e : Entry ep s) (env : Ready .windows ep owner r c.replies)
    (bytes : NameBytes s c) : Binds ep s c := by
  intro u n effects p fit fd
  obtain ⟨_, prepared, dest, keep⟩ := prepareAddress e p
  obtain ⟨_, call, kept, raw⟩ := bindCall e prepared (keep.trans fd) dest
  cases reply : c.replies.bind with
  | error err =>
    rw [reply] at raw call
    have fail := call.cbz e true 52 90 true (by decide +kernel)
      (by rw [raw]; rfl) (by decide)
      (by change failed c.replies.bind = _; rw [reply]; rfl)
    simp only [bindOps, bindSocket, reply]
    exact rollbackCall (op := .bind) (err := err) (by rw [pending, reply]; rfl) e fail kept (by omega)
  | ok val =>
    cases val
    rw [reply] at raw call
    have pass := call.cbz e true 52 78 false (by decide +kernel)
      (by rw [raw]; rfl) (by decide)
      (by change failed c.replies.bind = _; rw [reply]; rfl)
    simp only [bindOps, bindSocket, reply]
    exact continueCall (op := .bind) (by rw [pending, reply]; rfl)
      (nameResult e env bytes pass (by omega) kept)

theorem socketResult (e : Entry ep s) (env : Ready .windows ep owner r c.replies)
    (bytes : StartupBytes s c) (name : NameBytes s c) (version : c.replies.startup = .ok 0x202) :
    Completes ep s c [entryReceipt s ep c .startup] (acquire .windows ep c.replies)
      (acquireOps ep c.replies) := by
  cases reply : c.replies.socket with
  | error err =>
    simp only [acquire, acquireOps, reply, Completes, stream, record, pending]
    exact denied e bytes version reply
  | ok h =>
    obtain ⟨_, run, fd⟩ := familyBranch e env bytes version reply
    have same : allocated c.replies = h := by rw [allocated, reply]
    have endPath := familyResult e (bindResult e env name) run fd
    simp only [acquire, acquireOps, reply]
    rw [← same]
    exact continueCall (op := .socket) (by rw [pending, reply]; rfl) endPath

def Done (ep : UDPEndpoint) (s : State) (c : Environment) : Prop :=
  Complete ep s c (reference .windows ep c.replies).output (nativeTrace (scratch s) ep c.toExchange) 220

theorem execute (e : Entry ep s) (env : Ready .windows ep owner r c.replies)
    (startup : StartupBytes s c) (name : NameBytes s c) : Done ep s c := by
  change Completes ep s c [] (reference .windows ep c.replies) (schedule ep c.replies)
  cases reply : c.replies.startup with
  | error err =>
    simp only [reference, winsock, ↓reduceIte, schedule, reply, Completes, stream, record]
    exact startupFailure e env reply
  | ok version =>
    by_cases valid : version = 0x202
    · subst version
      simp only [reference, winsock, ↓reduceIte, schedule, reply]
      exact continueCall (op := .startup) (by rfl) (socketResult e env startup name reply)
    · simp only [reference, winsock, ↓reduceIte, schedule, reply, valid, Completes, stream, record]
      exact mismatch e startup reply valid

end Discv5.ShellOpen.ARM64.Windows
