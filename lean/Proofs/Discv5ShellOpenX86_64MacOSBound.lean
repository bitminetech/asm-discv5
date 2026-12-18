import Proofs.Discv5ShellOpenX86_64MacOSBind

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellClose.Windows (ResourceState)
open Discv5.ShellOpen.Linux (allocated)

variable {owner : Nat} {r : ResourceState}

omit host in
theorem priorOps (s : Cpu) (ep : UDPEndpoint) (c : Exchange) :
    visited (beforeBind s ep c) = prefixOps ep := by unfold beforeBind prefixOps; split <;> rfl

theorem configuredResult (config : Configured ep s c flags) :
    (reference .macos ep c.replies).output =
      (bindSocket .macos ep c.replies (allocated c.replies)).output ∧
    nativeTrace (scratch s) ep c = beforeBind s ep c ++
      (.bind :: afterBind c.replies : List Operation).map (record s ep c) := by
  obtain ⟨⟨h, got⟩, dual, _⟩ := config
  unfold reference nativeTrace beforeBind schedule record receipt asked
  by_cases v6 : family ep = 6
  · simp only [winsock, darwin, Bool.false_eq_true, ↓reduceIte, got, acquire, issue, setFamily, v6,
      dual v6, setMode, allocated, afterAcquire, prefixOps, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, and_self]
  · simp only [winsock, darwin, Bool.false_eq_true, ↓reduceIte, got, acquire, issue, setFamily, v6,
      setMode, allocated, afterAcquire, prefixOps, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, and_self]

def throughBind (s : Cpu) (ep : UDPEndpoint) (c : Exchange) :=
  beforeBind s ep c ++ [record s ep c .bind]

def Bound (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Clobbers) : Prop :=
  Configured ep s c flags ∧ c.replies.bind = .ok () ∧
    ∃ u, Path ep s c flags u (initialized ep) 58 106 (throughBind s ep c) ∧
      u.regs.r13 = (allocated c.replies).fd ∧ TLS u

theorem boundOrFailed {owner : Nat} {r : ResourceState} (e : Entry g ep s)
    (_env : Available ep owner r c) (config : Configured ep s c flags) : Done ep s c flags ∨ Bound ep s c flags := by
  obtain ⟨u, p, fd, tls⟩ := config.2.2
  obtain ⟨_, p51, src, tag, dst, same, same'⟩ := prepareSockaddr p e
  obtain ⟨_, a, dest, handle', tls'⟩ := runSockaddr e p51 src tag dst
  have keep := handle'.trans same
  have saved := tls'.trans same'
  obtain ⟨mid, b, handle, live, raw, err⟩ := bindCall e a (keep.trans fd) dest (saved.trans tls)
    (by rw [priorOps]; unfold prefixOps; split <;> simp)
  unfold returned at raw
  cases reply : c.replies.bind with
  | error code =>
    have d := (b.test e 57).branch e 70 .s 53 2 true rfl
      (by rw [sign,raw,reply]; change (0xffffffff#32).getLsbD 31 = true; decide +kernel)
      (by change (if failed c.replies.bind then 70 else 58) = _; rw [reply]; rfl)
    have exit := cleanup e d handle code live (err.trans (errno_failure (by simp [failureCode, reply, errorOf])))
      (by unfold beforeBind prefixOps; split <;> simp [visited, record, observed, asked, request, operation])
      (by decide)
    left
    obtain ⟨out, log⟩ := configuredResult config
    unfold Done
    rw [out, log]
    simp only [bindSocket, reply, afterBind, rollback, winsock, dropStartup,
      Bool.false_eq_true, ↓reduceIte, issue, Bool.false_and, List.map_cons, List.map_nil]
    rw [List.append_assoc] at exit
    exact exit
  | ok val =>
    cases val
    have d := (b.test e 57).branch e 58 .s 53 2 false rfl
      (by rw [sign,raw,reply]; change (0#32).getLsbD 31 = false; decide +kernel)
      (by change (if failed c.replies.bind then 70 else 58) = _; rw [reply]; rfl)
    exact .inr ⟨config, reply, _, d, handle, live⟩

end Discv5.ShellOpen.X86_64.MacOS
