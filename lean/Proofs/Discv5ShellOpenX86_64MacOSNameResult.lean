import Proofs.Discv5ShellOpenX86_64MacOSNameMemory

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

open Discv5.ShellReceive.X86_64.Linux (lea)

def ReadyEndpoint (ep : UDPEndpoint) (s : Cpu) (c : Exchange) (flags : Clobbers) : Prop :=
  Bound ep s c flags ∧ (∃ addr, c.replies.name = .ok addr) ∧
    ∃ u, Path ep s c flags u (initialized ep) 67 123 (throughName s ep c) ∧
      u.regs.r13 = (allocated c.replies).fd ∧ NameMemory s u c ∧
      u.regs.rdi = localBase s ∧ u.regs.rsi = s.regs.rdx + 24

theorem nameResult {owner : Nat} {r : ResourceState} (e : Entry g ep s)
    (_env : Available ep owner r c) (bound : Bound ep s c flags) : Done ep s c flags ∨ ReadyEndpoint ep s c flags := by
  obtain ⟨_,p58,handle,keep⟩ := bound.2.2
  obtain ⟨u,p,fd,live,raw,err,mem⟩ := nameCall e p58 handle keep
    (by unfold throughBind beforeBind prefixOps; split <;>
      simp [visited,record,observed,asked,request,operation])
  unfold returned at raw
  cases reply : c.replies.name with
  | error code =>
    have d := (p.test e 64).branch e 70 .s 19 2 true rfl
      (by rw [sign,raw,reply]; change (0xffffffff#32).getLsbD 31 = true; decide +kernel)
      (by change (if failed c.replies.name then 70 else 65) = _; rw [reply]; rfl)
    have exit := cleanup e d fd code live (err.trans (errno_failure (by simp [failureCode, reply, errorOf])))
      (by unfold throughBind beforeBind prefixOps; split <;>
        simp [visited, record, observed, asked, request, operation])
      (by decide)
    left
    obtain ⟨out, log⟩ := nameProjection bound
    unfold Done
    rw [out, log]
    simp only [inspectName, reply, rollback, winsock, dropStartup,
      Bool.false_eq_true, ↓reduceIte, issue, Bool.false_and]
    exact exit
  | ok addr =>
    have d := (p.test e 64).branch e 65 .s 19 2 false rfl
      (by rw [sign,raw,reply]; change (0#32).getLsbD 31 = false; decide +kernel)
      (by change (if failed c.replies.name then 70 else 65) = _; rw [reply]; rfl)
    have a := d.move e 66 (.mov .q (.reg .rdi) (.reg .rsp)) 3 .rdi _ rfl
      (moveRegister _ d.work.live _ _ _)
    have b := a.move e 67 (lea .rsi .r12 24) 5 .rsi _ rfl
      (moveAddress _ a.work.live _ _ _ _)
    exact .inr ⟨bound, ⟨addr,reply⟩, _,b,fd,mem,p.work.stack,congrArg (· + 24) p.work.event⟩

end Discv5.ShellOpen.X86_64.MacOS
