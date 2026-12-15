import Proofs.Discv5ShellReceiveMacOSInitial
import Proofs.Discv5ShellReceiveMacOSX86ReplayPeer

namespace Discv5.ShellReceive.MacOS.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.ShellEndpoint.X86_64 (input output continuation image)
open Discv5.ShellSend.X86_64.Linux (patchMemory patch_readN)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {s t : Cpu} {base stop a : Val} {exports : String → Val}
    {tr : List Access} {act : Action} {actions : List Action}

def ChildPrefix (base : Val) (s : Cpu) (tr : List Access) (t : Cpu) :=
  s.rip = LocalCall.target base .endpoint ∧
    Discv5.ShellEndpoint.X86_64.Segment .macos (LocalCall.target base .endpoint)
      (LocalCall.link base .endpoint) s tr t

abbrev Prefix (base stop : Val) (exports : String → Val) :=
  Initial (LinkedStep base stop) (Perform base exports) (ChildPrefix base)

private theorem take_endpoint (run : Discv5.ShellEndpoint.X86_64.Completed .macos base stop s tr t) (n : Nat) :
    ∃ mid, Discv5.ShellEndpoint.X86_64.Segment .macos base stop s (tr.take n) mid := by
  induction run generalizing n with
  | returned => rw [List.take_nil]; exact ⟨_,.nil _⟩
  | next live away fetch _ ih =>
    cases n with
    | zero => exact ⟨_,.nil _⟩
    | succ n =>
      obtain ⟨w,part⟩ := ih n
      exact ⟨w,.next live away fetch part⟩

theorem Perform.take_commutes (h : Perform base exports s act tr t) (b : BitVec 8)
    (safe : act.apart base a) (n : Nat) (small : n < tr.length) :
    ∃ mid, ChildPrefix base s (tr.take n) mid ∧
      ChildPrefix base (patch s a b) (tr.take n) (patch mid a b) := by
  cases h with
  | native => simp at small
  | endpoint pc entry link done =>
    have away : Endpoint.Elsewhere s a := by
      refine ⟨?_,safe.2.1,safe.2.2.1,safe.2.2.2⟩
      unfold Discv5.ShellEndpoint.X86_64.code
      rw [pc]
      exact safe.1
    obtain ⟨v,part⟩ := take_endpoint done n
    refine ⟨v,⟨pc,part⟩,pc,?_⟩
    rw [← pc,← link] at part ⊢
    exact Endpoint.prefix_patch entry a b away.text away.sender away.event away.link part

theorem Replay.take_commutes (run : Replay base stop exports s tr actions t) (b : BitVec 8)
    (separate : ∀ o ∈ tr, Independent a o) (access : ∀ e ∈ actions, e.apart base a) (n : Nat) :
    ∃ mid, Prefix base stop exports s (tr.take n) mid ∧
      Prefix base stop exports (patch s a b) (tr.take n) (patch mid a b) := by
  have rule : Series.Transfer (LinkedStep base stop) (Perform base exports) (ChildPrefix base)
      (fun u => patch u a b) (Action.patchAt a b) (Independent a) (Action.apart base a) :=
    ⟨fun run safe => LinkedRun.commute run b safe,fun h safe => h.commute b safe,
      fun h safe => h.take_commutes b safe⟩
  exact Series.take_commutes rule run separate access n

end Discv5.ShellReceive.MacOS.X86_64
