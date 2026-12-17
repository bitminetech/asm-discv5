import Equal.Discv5RequestEndX86_64
import Equal.Discv5RequestStartX86_64
import Equal.Discv5LookupStartX86_64
import Equal.Discv5LookupAdvanceX86_64
import ImportedProofs.Discv5Timers.Induction
import ImportedProofs.Discv5Timers.X86_64Prices

noncomputable section
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

structure Driver (l : Layout) (i : Input) (b : Calls) (allocated : Bool) (code : Word → Prop) (initial : Cpu) where
  retire : ∀ (r : Fin 32) (u : Cpu),
    RequestEnd.X86_64.Driver l (b.endingAt l (byteView u.mem) r) (b.answer r).book (b.retire r) (borrow l code) u
  ping : ∀ (j : Nat) (u : Cpu),
    RequestStart.X86_64.Driver (pingLayout l) b.ping (pingArgs l j) (borrow l code) u
  start : ∀ (u : Cpu),
    LookupStart.X86_64.Driver l (b.seedAt l (byteView u.mem)) b.seed.directory b.refresh (borrow l code) u
  advance : ∀ (k : Fin 4) (u : Cpu),
    LookupAdvance.X86_64.Driver (advanceLayout l) (b.advanceAt l (byteView u.mem) k) (b.row k).book (b.next k) (borrow l code) u

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Cpu}

inductive Event where
  | body (xs : List Access)
  | retire (xs : List Access) (ys : List RequestEnd.X86_64.Event)
  | ping (xs : List Access) (ys : List RequestStart.X86_64.Event)
  | start (xs : List Access) (ys : List LookupStart.X86_64.Event)
  | advance (xs : List Access) (ys : List LookupAdvance.X86_64.Event)

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .retire xs _ => xs
  | .ping xs _ => xs
  | .start xs _ => xs
  | .advance xs _ => xs

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .retire xs ys => xs.length + (ys.map RequestEnd.X86_64.Event.steps).sum
  | .ping xs ys => xs.length + (ys.map RequestStart.X86_64.Event.steps).sum
  | .start xs ys => xs.length + (ys.map LookupStart.X86_64.Event.steps).sum
  | .advance xs ys => xs.length + (ys.map LookupAdvance.X86_64.Event.steps).sum

def internal : Op → Prop
  | .retire _ | .ping _ | .start | .advance _ => False
  | _ => True

inductive Step (c : Driver l i b allocated code initial) : Op → Cpu → Event → Cpu → Prop where
  | body {s t op xs} (localOp : internal op)
      (path : Replay initial.rip (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l.scratch.base l.state i op).length) :
      Step c op s (.body xs) t
  | retire (r : Fin 32) {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (localTrace initial l.scratch.base l.state i (.retire r.val)).length)
      (child : RequestEnd.X86_64.Execution (c.retire r u) ys t) :
      Step c (.retire r.val) s (.retire xs ys) t
  | ping (j : Nat) {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (localTrace initial l.scratch.base l.state i (.ping j)).length)
      (child : RequestStart.X86_64.Execution (c.ping j u) ys t) :
      Step c (.ping j) s (.ping xs ys) t
  | start {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (localTrace initial l.scratch.base l.state i .start).length)
      (child : LookupStart.X86_64.Execution (c.start u) ys t) :
      Step c .start s (.start xs ys) t
  | advance (k : Fin 4) {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (localTrace initial l.scratch.base l.state i (.advance k.val)).length)
      (child : LookupAdvance.X86_64.Execution (c.advance k u) ys t) :
      Step c (.advance k.val) s (.advance xs ys) t

def Execution (c : Driver l i b allocated code initial) := Chain (Step c) (route i allocated) initial

def Reached (c : Driver l i b allocated code initial) := RequestDispatch.Prefix (Step c) (route i allocated) initial

variable {c : Driver l i b allocated code initial}

theorem local_unique {op : Op} {xs : List Access} {e : Event} (inside : internal op)
    (run : Replay initial.rip (continuation initial) s xs t) (size : xs.length = (localTrace initial l.scratch.base l.state i op).length)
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

end Discv5.Timers.X86_64
