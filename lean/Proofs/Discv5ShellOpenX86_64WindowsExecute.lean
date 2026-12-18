import Proofs.Discv5ShellOpenX86_64WindowsPublish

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

theorem nameResult (e : Entry g ep s) (env : Ready .windows ep owner r c.replies)
    (bytes : NameBytes s c flags) (p : Path ep s c flags u (started ep) 77 n log)
    (fit : n ≤ 120) (fd : u.regs.r13 = (allocated c.replies).fd) :
    Completes ep s c flags log (inspectName .windows c.replies (allocated c.replies))
      (.name :: match c.replies.name with | .error _ => rollbackOps c.replies | .ok _ => []) := by
  obtain ⟨_, call, kept, raw, mem⟩ := readName e p fd
  cases reply : c.replies.name with
  | error err =>
    rw [reply] at raw call
    have fail := (call.test e 83).branch e 89 .ne 21 2 true rfl
      (by rw [Cc.eval, test_low, raw]; rfl)
      (by change (if failed c.replies.name then 89 else 84 : Nat) = 89; rw [reply]; rfl)
    simp only [inspectName, reply]
    exact rollbackCall (op := .name) (err := err) (by rw [pending, reply]; rfl) e fail kept (by omega)
  | ok addr =>
    rw [reply] at raw call
    have pass := (call.test e 83).branch e 84 .ne 21 2 false rfl
      (by rw [Cc.eval, test_low, raw]; rfl)
      (by change (if failed c.replies.name then 89 else 84 : Nat) = 84; rw [reply]; rfl)
    have valid := env.name
    rw [reply] at valid
    exact continueCall (op := .name) (by rw [pending, reply]; rfl)
      (publish e pass (by omega) kept bytes mem valid reply)

theorem bindResult (e : Entry g ep s) (env : Ready .windows ep owner r c.replies)
    (bytes : NameBytes s c flags) : Binds ep s c flags := by
  intro u n log p fit fd
  obtain ⟨_, ready, src, tag, dst, same⟩ := prepareSockaddr p e
  obtain ⟨_, prepared, dest, keep⟩ := runSockaddr e ready src tag dst
  obtain ⟨_, call, kept, raw⟩ := bindCall e prepared dest (keep.trans (same.trans fd))
  cases reply : c.replies.bind with
  | error err =>
    rw [reply] at raw call
    have fail := (call.test e 76).branch e 89 .ne 57 2 true rfl
      (by rw [Cc.eval, test_low, raw]; rfl)
      (by change (if failed c.replies.bind then 89 else 77 : Nat) = 89; rw [reply]; rfl)
    simp only [bindOps, bindSocket, reply]
    exact rollbackCall (op := .bind) (err := err) (by rw [pending, reply]; rfl) e fail kept (by omega)
  | ok val =>
    cases val
    rw [reply] at raw call
    have pass := (call.test e 76).branch e 77 .ne 57 2 false rfl
      (by rw [Cc.eval, test_low, raw]; rfl)
      (by change (if failed c.replies.bind then 89 else 77 : Nat) = 77; rw [reply]; rfl)
    simp only [bindOps, bindSocket, reply]
    exact continueCall (op := .bind) (by rw [pending, reply]; rfl)
      (nameResult e env bytes pass (by omega) kept)

theorem socketResult (e : Entry g ep s) (env : Ready .windows ep owner r c.replies)
    (bytes : StartupBytes s c flags) (name : NameBytes s c flags) (version : c.replies.startup = .ok 0x202) :
    Completes ep s c flags [entryReceipt s ep c .startup] (acquire .windows ep c.replies)
      (acquireOps ep c.replies) := by
  cases reply : c.replies.socket with
  | error err =>
    simp only [acquire, acquireOps, reply, Completes, stream, record, pending]
    exact denied e bytes version reply
  | ok h =>
    obtain ⟨_, run, fd⟩ := acquired e env bytes version reply
    have same : allocated c.replies = h := by rw [allocated, reply]
    have endPath := familyResult e (bindResult e env name) run fd
    simp only [acquire, acquireOps, reply]
    rw [← same]
    exact continueCall (op := .socket) (by rw [pending, reply]; rfl) endPath

theorem execute (e : Entry g ep s) (env : Ready .windows ep owner r c.replies)
    (startup : StartupBytes s c flags) (name : NameBytes s c flags) : Done ep s c flags := by
  change Completes ep s c flags [] (reference .windows ep c.replies) (schedule ep c.replies)
  cases reply : c.replies.startup with
  | error err =>
    simp only [reference, winsock, ↓reduceIte, schedule, reply, Completes, stream, record]
    exact startupFailure e env flags reply
  | ok version =>
    by_cases valid : version = 0x202
    · subst version
      simp only [reference, winsock, ↓reduceIte, schedule, reply]
      exact continueCall (op := .startup) (by rfl) (socketResult e env startup name reply)
    · simp only [reference, winsock, ↓reduceIte, schedule, reply, valid, Completes, stream, record]
      exact mismatch e startup reply valid

end Discv5.ShellOpen.X86_64.Windows
