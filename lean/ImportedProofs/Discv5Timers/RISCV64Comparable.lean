import ImportedProofs.Discv5Timers.RISCV64Contract

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

open Discv5.Bucket.RISCV64 (stack Frame)
open RequestDispatch.RISCV64 (Linear)

variable {b' : Calls} {other s' t' u' : Machine} {c' : Driver p base l i b' allocated code other}

open Discv5.Bucket.RISCV64 (stackPointer slotAddress)

def SharedRetire {z z' : RequestEnd.Input} {book book' : LookupAdvance.Peers}
    {d d' : SendMessage.Input}
    (v : RequestEnd.RISCV64.Driver p base l z book d code u)
    (w : RequestEnd.RISCV64.Driver p base l z' book' d' code u') : Prop :=
  ∃ e : z = z', RequestEnd.RISCV64.Comparable v
    (cast (congrArg (fun q => RequestEnd.RISCV64.Driver p base l q book' d' code u') e.symm) w)

theorem SharedRetire.apply {z z' : RequestEnd.Input} {book book' : LookupAdvance.Peers}
    {d d' : SendMessage.Input}
    {v : RequestEnd.RISCV64.Driver p base l z book d code u}
    {w : RequestEnd.RISCV64.Driver p base l z' book' d' code u'}
    (h : SharedRetire v w) (en : RequestEnd.RISCV64.Boundary v) (en' : RequestEnd.RISCV64.Boundary w)
    {ys ys'} (run : RequestEnd.RISCV64.Execution v ys t) (run' : RequestEnd.RISCV64.Execution w ys' t') :
    ys = ys' ∧ z = z' ∧
      RequestEnd.Releases l z code book book' (ramView p u) (ramView p u') d d' (ramView p t) (ramView p t') := by
  obtain ⟨e,shared⟩ := h
  subst z'
  exact ⟨RISCV64.discv5_request_end.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ v w en en' shared _ _ _ _ run run',rfl,
    RISCV64.discv5_request_end.equal.disclosure _ _ _ _ _ _ _ _ _ _ _ v w en en' shared _ _ _ _ run run'⟩

def SharedRefresh {z z' : LookupStart.Input} {book book' : LookupStart.Directory}
    {d d' : SendMessage.Input}
    (v : LookupStart.RISCV64.Driver p base l z book d code u)
    (w : LookupStart.RISCV64.Driver p base l z' book' d' code u') : Prop :=
  ∃ e : z = z', LookupStart.RISCV64.Comparable v
    (cast (congrArg (fun q => LookupStart.RISCV64.Driver p base l q book' d' code u') e.symm) w)

theorem SharedRefresh.apply {z z' : LookupStart.Input} {book book' : LookupStart.Directory}
    {d d' : SendMessage.Input}
    {v : LookupStart.RISCV64.Driver p base l z book d code u}
    {w : LookupStart.RISCV64.Driver p base l z' book' d' code u'}
    (h : SharedRefresh v w) (en : LookupStart.RISCV64.Boundary v) (en' : LookupStart.RISCV64.Boundary w)
    {ys ys'} (run : LookupStart.RISCV64.Execution v ys t) (run' : LookupStart.RISCV64.Execution w ys' t') :
    ys = ys' ∧ z = z' ∧
      LookupStart.Releases l z code book book' (ramView p u) (ramView p u') d d' (ramView p t) (ramView p t') := by
  obtain ⟨e,shared⟩ := h
  subst z'
  exact ⟨RISCV64.discv5_lookup_start.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ v w en en' shared _ _ _ _ run run',rfl,
    RISCV64.discv5_lookup_start.equal.disclosure _ _ _ _ _ _ _ _ _ _ _ v w en en' shared _ _ _ _ run run'⟩

def SharedAdvance {z z' : LookupAdvance.Input} {book book' : LookupAdvance.Peers}
    {d d' : SendMessage.Input}
    (v : LookupAdvance.RISCV64.Driver p base l z book d code u)
    (w : LookupAdvance.RISCV64.Driver p base l z' book' d' code u') : Prop :=
  ∃ e : z = z', LookupAdvance.RISCV64.Comparable v
    (cast (congrArg (fun q => LookupAdvance.RISCV64.Driver p base l q book' d' code u') e.symm) w)

theorem SharedAdvance.apply {z z' : LookupAdvance.Input} {book book' : LookupAdvance.Peers}
    {d d' : SendMessage.Input}
    {v : LookupAdvance.RISCV64.Driver p base l z book d code u}
    {w : LookupAdvance.RISCV64.Driver p base l z' book' d' code u'}
    (h : SharedAdvance v w) (en : LookupAdvance.RISCV64.Boundary v) (en' : LookupAdvance.RISCV64.Boundary w)
    {ys ys'} (run : LookupAdvance.RISCV64.Execution v ys t) (run' : LookupAdvance.RISCV64.Execution w ys' t') :
    ys = ys' ∧ z = z' ∧
      LookupAdvance.Releases l z code book book' (ramView p u) (ramView p u') d d' (LookupAdvance.route z) (ramView p u) (ramView p u') (ramView p t) (ramView p t') := by
  obtain ⟨e,shared⟩ := h
  subst z'
  exact ⟨RISCV64.discv5_lookup_advance.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ v w en en' shared _ _ _ _ run run',rfl,
    RISCV64.discv5_lookup_advance.equal.disclosure _ _ _ _ _ _ _ _ _ _ _ v w en en' shared _ _ _ _ run run'⟩

/-- Public scheduling data and the public input of each reached child.
    Transport secrets, inactive storage and stack contents may differ. -/
structure Comparable (c : Driver p base l i b allocated code initial)
    (c' : Driver p base l i b' allocated code other) : Prop where
  stack : stackPointer initial = stackPointer other
  retire : ∀ (r : Fin 32) s s' u u', Reached c (.retire r.val) s → Reached c' (.retire r.val) s' →
    u = request_endCall s base l.scratch.base (request l r.val) → u' = request_endCall s' base l.scratch.base (request l r.val) →
    SharedRetire (c.retire r u) (c'.retire r u')
  ping : ∀ (j : Nat) s s' u u', Reached c (.ping j) s → Reached c' (.ping j) s' →
    u = request_startCall s base l.scratch.base (node l j) → u' = request_startCall s' base l.scratch.base (node l j) →
    RequestStart.RISCV64.Comparable (c.ping j u) (c'.ping j u')
  refresh : ∀ s s' u u', Reached c .start s → Reached c' .start s' →
    u = lookup_startCall s base l.scratch.base (l.state) → u' = lookup_startCall s' base l.scratch.base (l.state) →
    SharedRefresh (c.start u) (c'.start u')
  advance : ∀ (k : Fin 4) s s' u u', Reached c (.advance k.val) s → Reached c' (.advance k.val) s' →
    u = lookup_advanceCall s base l.scratch.base (lookup l k.val) → u' = lookup_advanceCall s' base l.scratch.base (lookup l k.val) →
    SharedAdvance (c.advance k u) (c'.advance k u')

theorem local_trace (same : Comparable c c') (op : Op) :
    localTrace initial base l.scratch.base l.state i op = localTrace other base l.scratch.base l.state i op := by
  have ptr := same.stack
  have saved (n : Nat) : spillTrace initial base n = spillTrace other base n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [spillTrace,spillTrace]
      split
      · rw [ih,slotAddress,slotAddress,stack,stack,ptr]
      · exact ih
  cases op <;> try rfl
  · rw [localTrace,localTrace,savedTrace,savedTrace,saved]; rfl
  · simp only [localTrace,exitTrace,restoreTrace,slotAddress,stack,ptr]

end Discv5.Timers.RISCV64
