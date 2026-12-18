import ImportedProofs.Discv5Timers.ARM64Permit

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

open Discv5.Bucket.ARM64 (stack savedBytes saved_length setupTrace)

/-- Per-operation limits include the exact wrapper length and the
    verified budget for the particular nested call, when present. -/
inductive Allowance (c : Driver l i b allocated code initial) : Op → Nat → Prop where
  | body (op : Op) (inside : internal op) : Allowance c op (localTrace initial l.scratch.base l.state i op).length
  | retire (r : Fin 32) (u : State) (ks : List Nat)
      (prices : List.Forall₂ (RequestEnd.ARM64.Allowance (c.retire r u))
        (RequestEnd.route (b.endingAt l u.mem r)) ks) :
      Allowance c (.retire r.val) ((localTrace initial l.scratch.base l.state i (.retire r.val)).length + ks.sum)
  | ping (j : Nat) (u : State) (ks : List Nat)
      (prices : List.Forall₂ (RequestStart.ARM64.Allowance (c.ping j u))
        (RequestStart.script (pingLayout l) u.mem) ks) :
      Allowance c (.ping j) ((localTrace initial l.scratch.base l.state i (.ping j)).length + ks.sum)
  | start (u : State) (ks : List Nat)
      (prices : List.Forall₂ (LookupStart.ARM64.Allowance (c.start u))
        (LookupStart.route (b.seedAt l u.mem)) ks) :
      Allowance c .start ((localTrace initial l.scratch.base l.state i .start).length + ks.sum)
  | advance (k : Fin 4) (u : State) (ks : List Nat)
      (prices : List.Forall₂ (LookupAdvance.ARM64.Allowance (c.advance k u))
        (LookupAdvance.route (b.advanceAt l u.mem k)) ks) :
      Allowance c (.advance k.val) ((localTrace initial l.scratch.base l.state i (.advance k.val)).length + ks.sum)

def Budget (c : Driver l i b allocated code initial) (total : Nat) :=
  ∃ ks, List.Forall₂ (Allowance c) (route i allocated) ks ∧ total ≤ ks.sum

theorem bounds {xs es} (run : Chain (Audit c) xs s es t) :
    ∃ ks, List.Forall₂ (Allowance c) xs ks ∧ (es.map Event.steps).sum ≤ ks.sum := by
  induction run with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons one _ ih =>
    obtain ⟨ks,tail,le⟩ := ih
    cases one with
    | body inside _ =>
      exact ⟨_ :: ks,.cons (.body _ inside) tail,Nat.add_le_add (le_refl _) le⟩
    | @retire r _ u _ _ _ _ _ _ en child =>
      obtain ⟨ns,prices,bound⟩ := (ARM64.discv5_request_end.equal.termination _ _ _ _ _ _ (c.retire r u) en).2 _ _ child |>.2
      exact ⟨_ :: ks,.cons (.retire r u ns prices) tail,
        Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @ping j _ u _ _ _ _ _ _ en child =>
      obtain ⟨ns,prices,bound⟩ := (ARM64.discv5_request_start.equal.termination _ _ _ _ _ (c.ping j u) en).2 _ _ child |>.2
      exact ⟨_ :: ks,.cons (.ping j u ns prices) tail,
        Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @start _ u _ _ _ _ _ _ en child =>
      obtain ⟨ns,prices,bound⟩ := (ARM64.discv5_lookup_start.equal.termination _ _ _ _ _ _ (c.start u) en).2 _ _ child |>.2
      exact ⟨_ :: ks,.cons (.start u ns prices) tail,
        Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @advance k _ u _ _ _ _ _ _ en child =>
      obtain ⟨ns,prices,bound⟩ := (ARM64.discv5_lookup_advance.equal.termination _ _ _ _ _ _ (c.advance k u) en).2 _ _ child |>.2
      exact ⟨_ :: ks,.cons (.advance k u ns prices) tail,
        Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (g : Entry c) {es} (run : Execution c es t) :
    es.length ≤ 558 ∧ (es.flatMap Event.wrapper).length ≤ 13392 ∧ Budget c (es.map Event.steps).sum :=
  ⟨(steps_bound run).1,(steps_bound run).2,bounds (g.complete.2 _ _ run).1⟩

end Discv5.Timers.ARM64
