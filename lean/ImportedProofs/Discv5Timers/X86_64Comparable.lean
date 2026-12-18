import ImportedProofs.Discv5Timers.X86_64Contract

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation spillAddress)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.X86_64 (fixedRegs)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

variable {auth : MsgFinish.X86_64.Authority}



variable {b' : Calls} {other s' t' u' : Cpu} {c' : Driver l i b' allocated code other}


def SharedRetire {z z' : RequestEnd.Input} {book book' : LookupAdvance.Peers}
    {d d' : SendMessage.Input}
    (v : RequestEnd.X86_64.Driver l z book d code u)
    (w : RequestEnd.X86_64.Driver l z' book' d' code u') : Prop :=
  ∃ e : z = z', RequestEnd.X86_64.Comparable v
    (cast (congrArg (fun q => RequestEnd.X86_64.Driver l q book' d' code u') e.symm) w)

theorem SharedRetire.apply {z z' : RequestEnd.Input} {book book' : LookupAdvance.Peers}
    {d d' : SendMessage.Input}
    {v : RequestEnd.X86_64.Driver l z book d code u}
    {w : RequestEnd.X86_64.Driver l z' book' d' code u'}
    (h : SharedRetire v w) (en : RequestEnd.X86_64.Boundary auth v) (en' : RequestEnd.X86_64.Boundary auth w)
    {ys ys'} (run : RequestEnd.X86_64.Execution v ys t) (run' : RequestEnd.X86_64.Execution w ys' t') :
    ys = ys' ∧ z = z' ∧
      RequestEnd.Releases l z code book book' (byteView u.mem) (byteView u'.mem) d d' (byteView t.mem) (byteView t'.mem) := by
  obtain ⟨e,shared⟩ := h
  subst z'
  exact ⟨X86_64.discv5_request_end.equal.publicTrace _ _ _ _ _ _ _ _ _ auth v w en en' shared _ _ _ _ run run',rfl,
    X86_64.discv5_request_end.equal.disclosure _ _ _ _ _ _ _ _ _ auth v w en en' shared _ _ _ _ run run'⟩

def SharedRefresh {z z' : LookupStart.Input} {book book' : LookupStart.Directory}
    {d d' : SendMessage.Input}
    (v : LookupStart.X86_64.Driver l z book d code u)
    (w : LookupStart.X86_64.Driver l z' book' d' code u') : Prop :=
  ∃ e : z = z', LookupStart.X86_64.Comparable v
    (cast (congrArg (fun q => LookupStart.X86_64.Driver l q book' d' code u') e.symm) w)

theorem SharedRefresh.apply {z z' : LookupStart.Input} {book book' : LookupStart.Directory}
    {d d' : SendMessage.Input}
    {v : LookupStart.X86_64.Driver l z book d code u}
    {w : LookupStart.X86_64.Driver l z' book' d' code u'}
    (h : SharedRefresh v w) (en : LookupStart.X86_64.Boundary auth v) (en' : LookupStart.X86_64.Boundary auth w)
    {ys ys'} (run : LookupStart.X86_64.Execution v ys t) (run' : LookupStart.X86_64.Execution w ys' t') :
    ys = ys' ∧ z = z' ∧
      LookupStart.Releases l z code book book' (byteView u.mem) (byteView u'.mem) d d' (byteView t.mem) (byteView t'.mem) := by
  obtain ⟨e,shared⟩ := h
  subst z'
  exact ⟨X86_64.discv5_lookup_start.equal.publicTrace _ _ _ _ _ _ _ _ _ auth v w en en' shared _ _ _ _ run run',rfl,
    X86_64.discv5_lookup_start.equal.disclosure _ _ _ _ _ _ _ _ _ auth v w en en' shared _ _ _ _ run run'⟩

def SharedAdvance {z z' : LookupAdvance.Input} {book book' : LookupAdvance.Peers}
    {d d' : SendMessage.Input}
    (v : LookupAdvance.X86_64.Driver l z book d code u)
    (w : LookupAdvance.X86_64.Driver l z' book' d' code u') : Prop :=
  ∃ e : z = z', LookupAdvance.X86_64.Comparable v
    (cast (congrArg (fun q => LookupAdvance.X86_64.Driver l q book' d' code u') e.symm) w)

theorem SharedAdvance.apply {z z' : LookupAdvance.Input} {book book' : LookupAdvance.Peers}
    {d d' : SendMessage.Input}
    {v : LookupAdvance.X86_64.Driver l z book d code u}
    {w : LookupAdvance.X86_64.Driver l z' book' d' code u'}
    (h : SharedAdvance v w) (en : LookupAdvance.X86_64.Boundary auth v) (en' : LookupAdvance.X86_64.Boundary auth w)
    {ys ys'} (run : LookupAdvance.X86_64.Execution v ys t) (run' : LookupAdvance.X86_64.Execution w ys' t') :
    ys = ys' ∧ z = z' ∧
      LookupAdvance.Releases l z code book book' (byteView u.mem) (byteView u'.mem) d d' (LookupAdvance.route z) (byteView u.mem) (byteView u'.mem) (byteView t.mem) (byteView t'.mem) := by
  obtain ⟨e,shared⟩ := h
  subst z'
  exact ⟨X86_64.discv5_lookup_advance.equal.publicTrace _ _ _ _ _ _ _ _ _ auth v w en en' shared _ _ _ _ run run',rfl,
    X86_64.discv5_lookup_advance.equal.disclosure _ _ _ _ _ _ _ _ _ auth v w en en' shared _ _ _ _ run run'⟩

/-- Public scheduling data and the public input of each reached child.
    Transport secrets, inactive storage and stack contents may differ. -/
structure Comparable (c : Driver l i b allocated code initial)
    (c' : Driver l i b' allocated code other) : Prop where
  start : initial.rip = other.rip
  stack : initial.regs.rsp = other.regs.rsp
  retire : ∀ (r : Fin 32) s s' u u', Reached c (.retire r.val) s → Reached c' (.retire r.val) s' →
    u = request_endCall initial.rip s → u' = request_endCall other.rip s' →
    SharedRetire (c.retire r u) (c'.retire r u')
  ping : ∀ (j : Nat) s s' u u', Reached c (.ping j) s → Reached c' (.ping j) s' →
    u = request_startCall initial.rip s → u' = request_startCall other.rip s' →
    RequestStart.X86_64.Comparable (c.ping j u) (c'.ping j u')
  refresh : ∀ s s' u u', Reached c .start s → Reached c' .start s' →
    u = lookup_startCall initial.rip s → u' = lookup_startCall other.rip s' →
    SharedRefresh (c.start u) (c'.start u')
  advance : ∀ (k : Fin 4) s s' u u', Reached c (.advance k.val) s → Reached c' (.advance k.val) s' →
    u = lookup_advanceCall initial.rip s → u' = lookup_advanceCall other.rip s' →
    SharedAdvance (c.advance k u) (c'.advance k u')

theorem local_trace (same : Comparable c c') (op : Op) :
    localTrace initial l.scratch.base l.state i op = localTrace other l.scratch.base l.state i op := by
  have ptr := same.stack
  have localOp : observe (afterPush initial 6) (instructionAt ⟨6, by decide⟩) =
      observe (afterPush other 6) (instructionAt ⟨6, by decide⟩) := by
    change Access.mk (initial.rip + BitVec.ofNat 64 offsets[6]!) 4 none none =
      Access.mk (other.rip + BitVec.ofNat 64 offsets[6]!) 4 none none
    rw [same.start]
  cases op <;> simp only [localTrace,savedTrace,localOp,prologueTrace,prologueEvent,
    spillAddress,finishTrace,popTrace,popEvent,stack,ptr,same.start]

end Discv5.Timers.X86_64
