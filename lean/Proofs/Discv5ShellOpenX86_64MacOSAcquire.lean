import Proofs.Discv5ShellOpenX86_64MacOSErrors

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

structure Available (ep : UDPEndpoint) (owner : Nat) (r : ResourceState) (c : Exchange) : Prop where
  ready : Ready .macos ep owner r c.replies
  tls : c.tls = host.tls

theorem socketReply (e : Entry g ep s) (tls : c.tls = host.tls) (flags : Clobbers) :
    ∃ t, Path ep s c flags t (initialized ep) 34 40 [record s ep c .errnoAddress, record s ep c .socket] ∧
      t.regs.rax.truncate 32 = (returned c .socket).truncate 32 ∧
      Errno t = errno c .socket ∧ TLS t := by
  obtain ⟨t,p,args,keep⟩ := socketArgs e c flags tls
  have call := p.issue .socket e (by simp [visited,record,observed,asked,request,operation]) args
  exact ⟨_,call,low s t c flags .socket,readTLS s t c flags .socket,(gate_r15 s t flags .socket).trans keep⟩

theorem denied (e : Entry g ep s) (env : Available ep owner r c) {code : UInt32}
    (reply : c.replies.socket = .error code) (flags : Clobbers) : Done ep s c flags := by
  obtain ⟨u, p, raw, err, live⟩ := socketReply e env.tls flags
  have a := (p.test e 35).branch e 74 .s 155 6 true rfl
    (by rw [sign,raw,returned,reply]; change (0xffffffff#32).getLsbD 31 = true; decide +kernel)
    (by change (if failed c.replies.socket then 74 else 36) = _; rw [reply]; rfl)
  have b := a.readError e 75 code live
    (err.trans (errno_failure (by simp [failureCode,reply,errorOf])))
  have completed := report e b (errorWord code) rfl (by decide)
  unfold Done nativeTrace schedule reference
  simp only [reply, winsock, darwin, Bool.false_eq_true, ↓reduceIte, acquire, dropStartup, issue]
  exact completed

theorem acquired (e : Entry g ep s) (env : Available ep owner r c) {h : Socket}
    (reply : c.replies.socket = .ok h) (flags : Clobbers) :
    ∃ u, Path ep s c flags u (initialized ep) 37 43 [record s ep c .errnoAddress, record s ep c .socket] ∧
      u.regs.r13 = (allocated c.replies).fd ∧ TLS u := by
  obtain ⟨u,p,raw,_,tls⟩ := socketReply e env.tls flags
  have valid := env.ready.socket
  rw [reply] at valid
  rw [returned,reply] at raw
  obtain ⟨clear,ext⟩ := descriptor (r := r) (h := h) valid
  have flag : (u.regs.rax.truncate 32).getLsbD 31 = false := by rw [raw]; exact clear
  have a := (p.test e 35).branch e 36 .s 155 6 false rfl
    (by rw [sign]; exact flag)
    (by change (if failed c.replies.socket then 74 else 36) = _; rw [reply]; rfl)
  have b := a.move e 37 (.movx .sign .q .d .r13 (.reg .rax)) 3 .r13 _ rfl
    (extendFD _ a.work.live flag)
  refine ⟨_,b,?_,tls⟩
  change (u.regs.rax.truncate 32).signExtend 64 = _
  rw [raw,allocated,reply]; exact ext

end Discv5.ShellOpen.X86_64.MacOS
