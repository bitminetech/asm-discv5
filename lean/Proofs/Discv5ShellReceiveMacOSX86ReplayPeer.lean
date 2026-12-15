import Proofs.Discv5ShellReceiveMacOSX86Replay
import Proofs.Discv5ShellReceiveMacOSX86EndpointFrame
import Proofs.Discv5ShellReceiveMacOSX86LinkedFrame

namespace Discv5.ShellReceive.MacOS.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.ShellEndpoint.X86_64 (input output continuation image)
open Discv5.ShellSend.X86_64.Linux (patchMemory patch_readN)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {s t : Cpu} {base stop a : Val} {exports : String → Val}
    {tr : List Access} {act : Action} {actions : List Action}

def Action.patchAt (a : Val) (b : BitVec 8) : Action → Action
  | .native op arg sp link abi r =>
    .native op arg sp link abi {r with memory := patchMemory r.memory a b}
  | .endpoint sender event sp => .endpoint sender event sp

def Action.apart (base a : Val) : Action → Prop
  | .native op _ sp _ _ _ =>
    (∀ i < 8, a ≠ sp + BitVec.ofNat 64 i) ∧
    (op = .armQueue → ∀ i < 8, a ≠ sp + 8 + BitVec.ofNat 64 i)
  | .endpoint sender event sp =>
    ¬ (Region.mk (LocalCall.target base .endpoint) (image .macos).length).Contains a ∧
    ¬ (Region.mk sender 24).Contains a ∧ ¬ (Region.mk event 32).Contains a ∧
    ¬ (Region.mk sp 8).Contains a

theorem Perform.commute (h : Perform base exports s act tr t) (b : BitVec 8)
    (safe : act.apart base a) :
    Perform base exports (patch s a b) (act.patchAt a b) tr (patch t a b) := by
  cases h with
  | @native op abi r pc =>
    have ret : continuation (patch s a b) = continuation s :=
      patch_readN _ _ _ _ _ safe.1
    have arg : request op (patch s a b) = request op s := by
      cases op <;> try rfl
      have last : (patch s a b).mem.readSize .q ((patch s a b).regs.rsp+8) =
          s.mem.readSize .q (s.regs.rsp+8) := patch_readN _ _ _ _ _ (safe.2 rfl)
      simp only [request, last]
      rfl
    let res := {r with memory := patchMemory r.memory a b}
    have run := Perform.native (base := base) (exports := exports) (s := patch s a b)
      (op := op) (abi := abi) (result := res) pc
    have after : resume (patch s a b) abi res = patch (resume s abi r) a b := by
      change (patch s a b).mem.readSize .q (patch s a b).regs.rsp = _ at ret
      unfold resume nativeReturn
      rw [ret]
      rfl
    rw [after, ret, arg] at run
    exact run
  | endpoint pc entry link done =>
    have away : Endpoint.Elsewhere s a := by
      refine ⟨?_,safe.2.1,safe.2.2.1,safe.2.2.2⟩
      unfold Discv5.ShellEndpoint.X86_64.code
      rw [pc]
      exact safe.1
    refine .endpoint (s := patch s a b) pc (away.entry entry b)
      ((away.link_same entry b).trans link) ?_
    rw [← pc,← link] at done ⊢
    exact away.commute entry b done

theorem Replay.commute (run : Replay base stop exports s tr actions t) (b : BitVec 8)
    (separate : ∀ o ∈ tr, Independent a o) (access : ∀ e ∈ actions, e.apart base a) :
    Replay base stop exports (patch s a b) tr (actions.map (Action.patchAt a b)) (patch t a b) := by
  induction run with
  | finish path => exact .finish (LinkedRun.commute path b separate)
  | boundary front effect _ ih =>
    refine .boundary (LinkedRun.commute front b ?_) (effect.commute b (access _ (by simp)))
      (ih ?_ ?_)
    · exact fun _ h => separate _ (List.mem_append_left _ (List.mem_append_left _ h))
    · exact fun _ h => separate _ (List.mem_append_right _ h)
    · exact fun _ h => access _ (List.mem_cons_of_mem _ h)

end Discv5.ShellReceive.MacOS.X86_64
