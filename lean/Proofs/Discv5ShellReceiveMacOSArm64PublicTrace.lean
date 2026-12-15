import Proofs.Discv5ShellReceiveMacOSArm64PrivateReply
import Proofs.Discv5ShellReceiveMacOSArm64LoadedReturn

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}


variable {watch hidden : Address → Prop} {trace : Trace}
    {events changed : List Binding.Event} {xs : List Observation}

/-- The entire machine differs only by writes in the private region. -/
def PrivateDifference (hidden : Address → Prop) (a b : State) :=
  (∃ edits, Confined hidden edits ∧ b = changeBytes edits a) ∧
    ∀ p, ¬ hidden p → b.mem.cells p = a.mem.cells p

theorem private_difference {edits : ByteEdits} (ok : Confined hidden edits) (s : State) :
    PrivateDifference hidden s (changeBytes edits s) := by
  refine ⟨⟨edits,ok,rfl⟩,?_⟩
  intro p hp
  refine ByteEdits.preserve (P := fun v : State => v.mem.cells p = s.mem.cells p) rfl ?_
  intro v prev w m
  have ne : p ≠ w.1 := fun eq => hp (eq.symm ▸ ok w m)
  simp only [patch,State.setMem,Memory.write8,if_neg ne,prev]

theorem private_clock (g : Grants i) {seed loaded : ByteEdits}
    {post : State} (ok : ∀ w ∈ loaded, Clock.Elsewhere (Now.childState i.s) w.1)
    (apart : ∀ w ∈ seed, Clock.Elsewhere (Now.childState i.s) w.1)
    (run : Clock.Complete i.s i.api samples.first (changeBytes loaded (Now.childState i.s)) trace.start.clock post) :
    Clock.Complete i.s i.api samples.first (changeBytes (loaded ++ seed) (Now.childState i.s)) trace.start.clock
      (changeBytes seed post) := by
  induction seed generalizing loaded post with
  | nil => simpa only [List.append_nil] using run
  | cons w ws ih =>
    have free := apart w (List.mem_cons_self ..)
    have first := Clock.edited_full g.entry.wait ok free run w.2
    have safe : ∀ d ∈ loaded ++ [w], Clock.Elsewhere (Now.childState i.s) d.1 := by
      intro d m
      rcases List.mem_append.mp m with early|last
      · exact ok d early
      obtain rfl := List.mem_singleton.mp last
      exact free
    have next := ih (post := patch post w.1 w.2) safe
      (fun _ m => apart _ (List.mem_cons_of_mem _ m)) (by
        simpa only [changeBytes,ByteEdits.applyTo,List.foldl_append,List.foldl_cons,
          List.foldl_nil] using first)
    rw [List.append_assoc,List.singleton_append] at next
    exact next

/-- Public native results fix the entry and clock traces and every
loaded instruction observation, including the loader and the child calls. -/
theorem AtBoundary.simulate (h : AtBoundary watch i l samples trace xs events t)
    (g : Grants i) (load : LoadGrants watch i l)
    {seed : ByteEdits} (input : Confined hidden seed)
    (subset : ∀ a, hidden a → watch a)
    (same : Aligned (Binding.PublicEvent hidden) events changed) :
    ∃ u, Physical i.s i.exports i.api l.binder samples (l.writes ++ seed) trace xs changed u ∧
      ExternalPC i.s.pc u.pc ∧ PrivateDifference hidden t u := by
  obtain ⟨⟨entry,after,clock,path⟩,last,_,_,_,_,safe⟩ := h
  have sim := Binding.private_simulation (hidden := hidden) i.s.pc
    (i.s.readReg64 .lr) l.binder i.exports
  obtain ⟨edits,ok,run⟩ := sim.run (edits := seed) path
    (fun o m a ha => (safe a (subset a ha)).body o m)
    (fun e m a ha => (safe a (subset a ha)).boundaries e m)
    same input
  have begin := LinkedRun.changes (edits := seed) entry
    (fun w m => (safe _ (subset _ (input w m))).before)
  have now := private_clock (loaded := l.writes) (seed := seed) g
    (fun w m => (load.initial.safe w m).clock)
    (fun w m => (safe _ (subset _ (input w m))).now) clock
  refine ⟨_,⟨?_,_,now,run⟩,
    ByteEdits.preserve (put := patch) (P := fun v : State => ExternalPC i.s.pc v.pc)
      last (fun _ prev _ _ => prev),private_difference ok _⟩
  simpa only [changeBytes,ByteEdits.applyTo,List.foldl_append] using begin

theorem AtBoundary.public_trace (h : AtBoundary watch i l samples trace xs events t)
    (g : Grants i) (load : LoadGrants watch i l)
    {seed : ByteEdits} (input : Confined hidden seed)
    (subset : ∀ a, hidden a → watch a)
    (same : Aligned (Binding.PublicEvent hidden) events changed)
    {other : Trace} {actual : List Observation} {out : State}
    (run : Physical i.s i.exports i.api l.binder samples (l.writes ++ seed) other actual changed out)
    (last : ExternalPC i.s.pc out.pc) :
    trace.start.entry = other.start.entry ∧ trace.start.clock = other.start.clock ∧
      xs = actual ∧ PrivateDifference hidden t out := by
  obtain ⟨u,model,done,visible⟩ := h.simulate g load input subset same
  obtain ⟨before,clock,path,rfl⟩ :=
    model.unique g.entry.wait load.binder load.layout run done last
  exact ⟨before,clock,path,visible⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
