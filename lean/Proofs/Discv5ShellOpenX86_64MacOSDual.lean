import Proofs.Discv5ShellOpenX86_64MacOSOption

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

def prefixOps (ep : UDPEndpoint) : List Operation :=
  if family ep = 6 then [.errnoAddress, .socket, .setOption] else [.errnoAddress, .socket]

def beforeBind (s : Cpu) (ep : UDPEndpoint) (c : Exchange) : List Receipt :=
  (prefixOps ep).map (record s ep c)

def Configured (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Clobbers) : Prop :=
  (∃ h, c.replies.socket = .ok h) ∧ (family ep = 6 → c.replies.dual = .ok ()) ∧
    ∃ u, Path ep s c flags u (initialized ep) 48 62 (beforeBind s ep c) ∧
      u.regs.r13 = (allocated c.replies).fd ∧ TLS u

theorem dualResult (e : Entry g ep s) (_env : Available ep owner r c) {h : Socket}
    (got : c.replies.socket = .ok h) (ipv6 : family ep = 6)
    (p : Path ep s c flags u (initialized ep) 39 45 [record s ep c .errnoAddress, record s ep c .socket])
    (fd : u.regs.r13 = (allocated c.replies).fd) (tls : TLS u) : Done ep s c flags ∨ Configured ep s c flags := by
  obtain ⟨mid, a, handle, keep, raw, err⟩ := optionCall e p fd tls
    (by simp [visited, record, observed, asked, request, operation])
  unfold returned at raw
  cases reply : c.replies.dual with
  | error code =>
    have b := (a.test e 47).branch e 70 .s 85 2 true rfl
      (by rw [sign,raw, reply]; change (0xffffffff#32).getLsbD 31 = true; decide +kernel)
      (by change (if failed c.replies.dual then 70 else 48) = _; rw [reply]; rfl)
    have exit := cleanup e b handle code keep (err.trans (errno_failure (by simp [failureCode, reply, errorOf])))
      (by simp [visited, record, observed, asked, request, operation]) (by decide)
    left
    unfold Done nativeTrace schedule reference
    simp only [got, afterAcquire, ipv6, reply, winsock, darwin, Bool.false_eq_true, ↓reduceIte,
      acquire, setFamily, rollback, dropStartup, issue, Bool.false_and]
    exact exit
  | ok val =>
    cases val
    have b := (a.test e 47).branch e 48 .s 85 2 false rfl
      (by rw [sign,raw,reply]; change (0#32).getLsbD 31 = false; decide +kernel)
      (by change (if failed c.replies.dual then 70 else 48) = _; rw [reply]; rfl)
    refine .inr ⟨⟨h, got⟩, fun _ => reply, (tested mid).setRip (pcAt s.rip 48), ?_, handle, keep⟩
    unfold beforeBind prefixOps
    rw [if_pos ipv6]
    exact b

theorem configure (e : Entry g ep s) (env : Available ep owner r c) (flags : Clobbers) :
    Done ep s c flags ∨ Configured ep s c flags := by
  cases got : c.replies.socket with
  | error err => exact .inl (denied e env got flags)
  | ok sock =>
    obtain ⟨u,a,handle,keep⟩ := acquired e env got flags
    obtain ⟨mid,p,fd',tls'⟩ := familyBranch e a
    have fd := fd'.trans handle
    have tls := tls'.trans keep
    by_cases ipv6 : family ep = 6
    · rw [if_pos ipv6] at p
      exact dualResult e env got ipv6 p fd tls
    · rw [if_neg ipv6] at p
      refine .inr ⟨⟨sock, got⟩, fun yes => (ipv6 yes).elim, mid, ?_, fd, tls⟩
      unfold beforeBind prefixOps
      rw [if_neg ipv6]
      exact p.weaken (by decide)

end Discv5.ShellOpen.X86_64.MacOS
