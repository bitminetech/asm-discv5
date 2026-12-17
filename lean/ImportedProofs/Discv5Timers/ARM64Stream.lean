import Equal.Discv5RequestEndARM64
import Equal.Discv5RequestStartARM64
import Equal.Discv5LookupStartARM64
import Equal.Discv5LookupAdvanceARM64
import ImportedProofs.Discv5Timers.Induction
import ImportedProofs.Discv5Timers.ARM64Prices

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

structure Driver (l : Layout) (i : Input) (b : Calls) (allocated : Bool) (code : Word → Prop) (initial : State) where
  retire : ∀ (r : Fin 32) (u : State),
    RequestEnd.ARM64.Driver l (b.endingAt l u.mem r) (b.answer r).book (b.retire r) (borrow l code) u
  ping : ∀ (j : Nat) (u : State),
    RequestStart.ARM64.Driver (pingLayout l) b.ping (pingArgs l j) (borrow l code) u
  start : ∀ (u : State),
    LookupStart.ARM64.Driver l (b.seedAt l u.mem) b.seed.directory b.refresh (borrow l code) u
  advance : ∀ (k : Fin 4) (u : State),
    LookupAdvance.ARM64.Driver (advanceLayout l) (b.advanceAt l u.mem k) (b.row k).book (b.next k) (borrow l code) u

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}

inductive Event where
  | body (xs : List Access)
  | retire (xs : List Access) (ys : List RequestEnd.ARM64.Event)
  | ping (xs : List Access) (ys : List RequestStart.ARM64.Event)
  | start (xs : List Access) (ys : List LookupStart.ARM64.Event)
  | advance (xs : List Access) (ys : List LookupAdvance.ARM64.Event)

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .retire xs _ => xs
  | .ping xs _ => xs
  | .start xs _ => xs
  | .advance xs _ => xs

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .retire xs ys => xs.length + (ys.map RequestEnd.ARM64.Event.steps).sum
  | .ping xs ys => xs.length + (ys.map RequestStart.ARM64.Event.steps).sum
  | .start xs ys => xs.length + (ys.map LookupStart.ARM64.Event.steps).sum
  | .advance xs ys => xs.length + (ys.map LookupAdvance.ARM64.Event.steps).sum

def internal : Op → Prop
  | .retire _ | .ping _ | .start | .advance _ => False
  | _ => True

inductive Step (c : Driver l i b allocated code initial) : Op → State → Event → State → Prop where
  | body {s t op xs} (localOp : internal op)
      (path : Replay initial.pc (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l.scratch.base l.state i op).length) :
      Step c op s (.body xs) t
  | retire (r : Fin 32) {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (localTrace initial l.scratch.base l.state i (.retire r.val)).length)
      (child : RequestEnd.ARM64.Execution (c.retire r u) ys t) :
      Step c (.retire r.val) s (.retire xs ys) t
  | ping (j : Nat) {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (localTrace initial l.scratch.base l.state i (.ping j)).length)
      (child : RequestStart.ARM64.Execution (c.ping j u) ys t) :
      Step c (.ping j) s (.ping xs ys) t
  | start {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (localTrace initial l.scratch.base l.state i .start).length)
      (child : LookupStart.ARM64.Execution (c.start u) ys t) :
      Step c .start s (.start xs ys) t
  | advance (k : Fin 4) {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (localTrace initial l.scratch.base l.state i (.advance k.val)).length)
      (child : LookupAdvance.ARM64.Execution (c.advance k u) ys t) :
      Step c (.advance k.val) s (.advance xs ys) t

def Execution (c : Driver l i b allocated code initial) := Chain (Step c) (route i allocated) initial

def Reached (c : Driver l i b allocated code initial) := RequestDispatch.Prefix (Step c) (route i allocated) initial

variable {c : Driver l i b allocated code initial}

theorem local_unique {op : Op} {xs : List Access} {e : Event} (inside : internal op)
    (run : Replay initial.pc (continuation initial) s xs t) (size : xs.length = (localTrace initial l.scratch.base l.state i op).length)
    (other : Step c op s e u) : e = .body xs ∧ u = t := by
  cases other with
  | body _ replay len =>
    obtain ⟨rfl,rfl⟩ := replay.segment_unique run (len.trans size.symm)
    exact ⟨rfl,rfl⟩
  | _ => exact False.elim inside

theorem steps_bound {es} (run : Execution c es t) :
    es.length ≤ 558 ∧ (es.flatMap Event.wrapper).length ≤ 13392 := by
  have lengths {ops v w fs} (h : Chain (Step c) ops v fs w) :
      (fs.flatMap Event.wrapper).length = (ops.flatMap (localTrace initial l.scratch.base l.state i)).length := by
    induction h with
    | nil => rfl
    | cons first _ ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,ih]
      cases first <;> exact congrArg (· + _) (by assumption)
  unfold Execution at run
  rw [run.length,lengths run]
  exact ⟨route_size _ _,local_bound initial l.scratch.base l.state i allocated⟩

end Discv5.Timers.ARM64
