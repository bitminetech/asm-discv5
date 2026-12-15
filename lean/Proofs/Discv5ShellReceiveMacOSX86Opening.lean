import Proofs.Discv5ShellReceiveMacOSX86LocalPrefix

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSWait (WaitPlan)
namespace Timer

variable {tr : Trace} {p : ProcessView} {rights : Clock.Rights} {req : ReceiveRequest}

def firstTrace (s : Cpu) (mode : WaitPlan) : List Access :=
  match mode with
  | .timer _ => timerTrace s
  | other => pollTrace s other

def firstService : WaitPlan → Service
  | .timer _ => .cancellationState
  | _ => .poll

def firstRequest (s : Cpu) : WaitPlan → NativeRequest
  | .timer _ => .cancelState 0 (sp s+168)
  | other => .poll (sp s+152) 1 (UInt32.ofBitVec ((pollTimeout other).truncate 32))

def Opening (s : Cpu) (exports : String → Val) (api : Val) (c : ClockReply)
    (tr : Trace) (actions : List Action) (t : Cpu) :=
  let mode := waitPlan s c
  let op := firstService mode
  let xs := firstTrace s mode
  ∃ u rest, tr.body = xs ++ rest ∧ xs.length ≤ 15 ∧
    u.rip = exports op.symbol ∧ request op u = firstRequest s mode ∧
    Starts s api c tr xs u ∧ Replay s.rip (continuation s) exports u rest actions t ∧
    ∀ a, FirstApart s a → (∀ o ∈ xs, Independent a o) ∧
      ∀ b n, n ≤ tr.entry.length + tr.clock.length + xs.length →
        ∃ mid, AtCut s exports api c tr s n mid ∧
          AtCut s exports api c tr (patch s a b) n (patch mid a b)

theorem first_length (s : Cpu) (mode : WaitPlan) : (firstTrace s mode).length ≤ 15 := by
  have g : (guardTrace s).length ≤ 6 := by
    unfold guardTrace
    split <;> simp [deadlineTrace,horizonTrace,compareTrace]
  have n : (timeoutTrace s.rip mode).length ≤ 2 := by
    unfold timeoutTrace
    split <;> simp
  have p : (pollTrace s mode).length ≤ 15 := by
    simp only [pollTrace,recordTrace,List.length_append,List.length_cons,List.length_nil]
    omega
  cases mode with
  | timer due =>
    change (timerTrace s).length ≤ 15
    simp only [timerTrace,disableTrace,callTrace,List.length_append,List.length_cons,List.length_nil]
    omega
  | _ => exact p

theorem Execution.opening (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req) (layout : ExportLayout s.rip exports)
    (last : ExternalPC s.rip t.rip) : Opening s exports api c tr actions t := by
  have size := first_length s (waitPlan s c)
  unfold Opening
  dsimp only
  by_cases noTimer : NoTimer (waitPlan s c)
  · obtain ⟨v,rest,eq,ready,_,start,tail⟩ := h.poll e.start noTimer layout last
    have shape : firstTrace s (waitPlan s c) = pollTrace s (waitPlan s c) ∧
        firstService (waitPlan s c) = .poll ∧
        firstRequest s (waitPlan s c) = .poll (sp s+152) 1
          (UInt32.ofBitVec ((pollTimeout (waitPlan s c)).truncate 32)) := by
      rcases noTimer with mode | mode <;> rw [mode] <;> exact ⟨rfl,rfl,rfl⟩
    rw [shape.1,shape.2.1,shape.2.2]
    rw [shape.1] at size
    refine ⟨_,rest,eq,size,ready.poll,?_,start,tail,?_⟩
    · rw [ready.requestAt,ready.state.stack];rfl
    intro a free
    have safe := free.poll (waitPlan s c)
    exact ⟨safe,Execution.local_peer e.start.entry e.start.clock h free.toBeforeWait start eq safe⟩
  obtain ⟨due,mode⟩ : ∃ due, waitPlan s c = .timer due := by
    cases eq : waitPlan s c with
    | timer due => exact ⟨due,rfl⟩
    | infinite => exact (noTimer (.inr eq)).elim
    | immediate => exact (noTimer (.inl eq)).elim
  obtain ⟨_,rest,eq,_,_,pc,arg,_,_,start,tail⟩ := h.timer e mode layout last
  rw [mode] at size ⊢
  refine ⟨_,rest,eq,size,pc,arg,start,tail,?_⟩
  intro a free
  exact ⟨free.timer,Execution.local_peer e.start.entry e.start.clock h free.toBeforeWait start eq free.timer⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
