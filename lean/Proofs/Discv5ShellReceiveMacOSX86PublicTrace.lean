import Proofs.Discv5ShellReceiveMacOSX86PrivateReply
import Proofs.Discv5ShellReceiveMacOSX86LoadedReturn

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

open Discv5.ShellSend.X86_64.Linux (patch_outside)

variable {watch hidden : Val → Prop} {trace : Trace}
    {events changed : List Binding.Event}

/-- The entire machine differs only by writes in the private region. -/
def PrivateDifference (hidden : Val → Prop) (a b : Cpu) :=
  (∃ edits, Confined hidden edits ∧ b = changeBytes edits a) ∧
    ∀ p, ¬ hidden p → b.mem.read p = a.mem.read p

theorem private_difference {edits : ByteEdits} (ok : Confined hidden edits) (s : Cpu) :
    PrivateDifference hidden s (changeBytes edits s) := by
  refine ⟨⟨edits,ok,rfl⟩,?_⟩
  intro p hp
  refine ByteEdits.preserve (P := fun v : Cpu => v.mem.read p = s.mem.read p) rfl ?_
  intro v prev w m
  have ne : p ≠ w.1 := fun eq => hp (eq.symm ▸ ok w m)
  exact (patch_outside _ _ _ _ ne).trans prev

theorem private_clock (g : Loans i) {seed loaded : ByteEdits}
    {post : Cpu} (ok : ∀ w ∈ loaded, Clock.Elsewhere (clockChild i.s) w.1)
    (apart : ∀ w ∈ seed, Clock.Elsewhere (clockChild i.s) w.1)
    (run : Clock.Complete i.s i.api c (changeBytes loaded (clockChild i.s)) trace.clock post) :
    Clock.Complete i.s i.api c (changeBytes (loaded ++ seed) (clockChild i.s)) trace.clock
      (changeBytes seed post) := by
  induction seed generalizing loaded post with
  | nil => simpa only [List.append_nil] using run
  | cons w ws ih =>
    have free := apart w (List.mem_cons_self ..)
    have first := Clock.edited_full g.entry.start.entry g.entry.start.clock ok free run w.2
    have safe : ∀ d ∈ loaded ++ [w], Clock.Elsewhere (clockChild i.s) d.1 := by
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
theorem AtBoundary.simulate (h : AtBoundary watch i l c trace xs events t)
    (g : Loans i) (load : LoadGrants watch i l)
    {seed : ByteEdits} (input : Confined hidden seed)
    (subset : ∀ a, hidden a → watch a)
    (same : Aligned (Binding.PublicEvent hidden) events changed) :
    ∃ u, Physical i.s i.exports i.api l.binder c (l.writes ++ seed) trace xs changed u ∧
      ExternalPC i.s.rip u.rip ∧ PrivateDifference hidden t u := by
  obtain ⟨⟨entry,after,clock,path⟩,last,_,_,_,_,safe⟩ := h
  have sim := Binding.private_simulation (hidden := hidden) i.s.rip
    (continuation i.s) l.binder i.exports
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
    ByteEdits.preserve (put := patch) (P := fun v : Cpu => ExternalPC i.s.rip v.rip)
      last (fun _ prev _ _ => prev),private_difference ok _⟩
  simpa only [changeBytes,ByteEdits.applyTo,List.foldl_append] using begin

theorem AtBoundary.public_trace (h : AtBoundary watch i l c trace xs events t)
    (g : Loans i) (load : LoadGrants watch i l)
    {seed : ByteEdits} (input : Confined hidden seed)
    (subset : ∀ a, hidden a → watch a)
    (same : Aligned (Binding.PublicEvent hidden) events changed)
    {other : Trace} {actual : List Access} {out : Cpu}
    (run : Physical i.s i.exports i.api l.binder c (l.writes ++ seed) other actual changed out)
    (last : ExternalPC i.s.rip out.rip) :
    trace.entry = other.entry ∧ trace.clock = other.clock ∧
      xs = actual ∧ PrivateDifference hidden t out := by
  obtain ⟨u,model,done,visible⟩ := h.simulate g load input subset same
  obtain ⟨before,clock,path,rfl⟩ :=
    model.unique g.entry.start.entry load.binder load.layout run done last
  exact ⟨before,clock,path,visible⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
