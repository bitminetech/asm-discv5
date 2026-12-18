import ImportedProofs.Discv5Timers.ARM64Contract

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

variable {b' : Calls} {other s' t' u' : State} {c' : Driver l i b' allocated code other}

open Discv5.Bucket.ARM64 (saveTrace)

def SharedRetire {z z' : RequestEnd.Input} {book book' : LookupAdvance.Peers}
    {d d' : SendMessage.Input}
    (v : RequestEnd.ARM64.Driver l z book d code u)
    (w : RequestEnd.ARM64.Driver l z' book' d' code u') : Prop :=
  ∃ e : z = z', RequestEnd.ARM64.Comparable v
    (cast (congrArg (fun q => RequestEnd.ARM64.Driver l q book' d' code u') e.symm) w)

theorem SharedRetire.apply {z z' : RequestEnd.Input} {book book' : LookupAdvance.Peers}
    {d d' : SendMessage.Input}
    {v : RequestEnd.ARM64.Driver l z book d code u}
    {w : RequestEnd.ARM64.Driver l z' book' d' code u'}
    (h : SharedRetire v w) (en : RequestEnd.ARM64.Boundary v) (en' : RequestEnd.ARM64.Boundary w)
    {ys ys'} (run : RequestEnd.ARM64.Execution v ys t) (run' : RequestEnd.ARM64.Execution w ys' t') :
    ys = ys' ∧ z = z' ∧
      RequestEnd.Releases l z code book book' u.mem u'.mem d d' t.mem t'.mem := by
  obtain ⟨e,shared⟩ := h
  subst z'
  exact ⟨ARM64.discv5_request_end.equal.publicTrace _ _ _ _ _ _ _ _ _ v w en en' shared _ _ _ _ run run',rfl,
    ARM64.discv5_request_end.equal.disclosure _ _ _ _ _ _ _ _ _ v w en en' shared _ _ _ _ run run'⟩

def SharedRefresh {z z' : LookupStart.Input} {book book' : LookupStart.Directory}
    {d d' : SendMessage.Input}
    (v : LookupStart.ARM64.Driver l z book d code u)
    (w : LookupStart.ARM64.Driver l z' book' d' code u') : Prop :=
  ∃ e : z = z', LookupStart.ARM64.Comparable v
    (cast (congrArg (fun q => LookupStart.ARM64.Driver l q book' d' code u') e.symm) w)

theorem SharedRefresh.apply {z z' : LookupStart.Input} {book book' : LookupStart.Directory}
    {d d' : SendMessage.Input}
    {v : LookupStart.ARM64.Driver l z book d code u}
    {w : LookupStart.ARM64.Driver l z' book' d' code u'}
    (h : SharedRefresh v w) (en : LookupStart.ARM64.Boundary v) (en' : LookupStart.ARM64.Boundary w)
    {ys ys'} (run : LookupStart.ARM64.Execution v ys t) (run' : LookupStart.ARM64.Execution w ys' t') :
    ys = ys' ∧ z = z' ∧
      LookupStart.Releases l z code book book' u.mem u'.mem d d' t.mem t'.mem := by
  obtain ⟨e,shared⟩ := h
  subst z'
  exact ⟨ARM64.discv5_lookup_start.equal.publicTrace _ _ _ _ _ _ _ _ _ v w en en' shared _ _ _ _ run run',rfl,
    ARM64.discv5_lookup_start.equal.disclosure _ _ _ _ _ _ _ _ _ v w en en' shared _ _ _ _ run run'⟩

def SharedAdvance {z z' : LookupAdvance.Input} {book book' : LookupAdvance.Peers}
    {d d' : SendMessage.Input}
    (v : LookupAdvance.ARM64.Driver l z book d code u)
    (w : LookupAdvance.ARM64.Driver l z' book' d' code u') : Prop :=
  ∃ e : z = z', LookupAdvance.ARM64.Comparable v
    (cast (congrArg (fun q => LookupAdvance.ARM64.Driver l q book' d' code u') e.symm) w)

theorem SharedAdvance.apply {z z' : LookupAdvance.Input} {book book' : LookupAdvance.Peers}
    {d d' : SendMessage.Input}
    {v : LookupAdvance.ARM64.Driver l z book d code u}
    {w : LookupAdvance.ARM64.Driver l z' book' d' code u'}
    (h : SharedAdvance v w) (en : LookupAdvance.ARM64.Boundary v) (en' : LookupAdvance.ARM64.Boundary w)
    {ys ys'} (run : LookupAdvance.ARM64.Execution v ys t) (run' : LookupAdvance.ARM64.Execution w ys' t') :
    ys = ys' ∧ z = z' ∧
      LookupAdvance.Releases l z code book book' u.mem u'.mem d d' (LookupAdvance.route z) u.mem u'.mem t.mem t'.mem := by
  obtain ⟨e,shared⟩ := h
  subst z'
  exact ⟨ARM64.discv5_lookup_advance.equal.publicTrace _ _ _ _ _ _ _ _ _ v w en en' shared _ _ _ _ run run',rfl,
    ARM64.discv5_lookup_advance.equal.disclosure _ _ _ _ _ _ _ _ _ v w en en' shared _ _ _ _ run run'⟩

/-- Public scheduling data and the public input of each reached child.
    Transport secrets, inactive storage and stack contents may differ. -/
structure Comparable (c : Driver l i b allocated code initial)
    (c' : Driver l i b' allocated code other) : Prop where
  start : initial.pc = other.pc
  stack : initial.sp = other.sp
  retire : ∀ (r : Fin 32) s s' u u', Reached c (.retire r.val) s → Reached c' (.retire r.val) s' →
    u = request_endCall initial.pc s → u' = request_endCall other.pc s' →
    SharedRetire (c.retire r u) (c'.retire r u')
  ping : ∀ (j : Nat) s s' u u', Reached c (.ping j) s → Reached c' (.ping j) s' →
    u = request_startCall initial.pc s → u' = request_startCall other.pc s' →
    RequestStart.ARM64.Comparable (c.ping j u) (c'.ping j u')
  refresh : ∀ s s' u u', Reached c .start s → Reached c' .start s' →
    u = lookup_startCall initial.pc s → u' = lookup_startCall other.pc s' →
    SharedRefresh (c.start u) (c'.start u')
  advance : ∀ (k : Fin 4) s s' u u', Reached c (.advance k.val) s → Reached c' (.advance k.val) s' →
    u = lookup_advanceCall initial.pc s → u' = lookup_advanceCall other.pc s' →
    SharedAdvance (c.advance k u) (c'.advance k u')

theorem local_trace (same : Comparable c c') (op : Op) :
    localTrace initial l.scratch.base l.state i op = localTrace other l.scratch.base l.state i op := by
  have ptr := same.stack
  cases op <;> simp only [localTrace,savedTrace,setupTrace,saveTrace,finishTrace,restoreTrace,
    restoreAccess,privateSP,stack,ptr,same.start]

end Discv5.Timers.ARM64
