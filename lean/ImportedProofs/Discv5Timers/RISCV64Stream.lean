import Equal.Discv5RequestEndRISCV64
import Equal.Discv5RequestStartRISCV64
import Equal.Discv5LookupStartRISCV64
import Equal.Discv5LookupAdvanceRISCV64
import ImportedProofs.Discv5Timers.Induction
import ImportedProofs.Discv5Timers.RISCV64Prices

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

structure Driver (p : Placement) (base : Word) (l : Layout) (i : Input) (b : Calls) (allocated : Bool) (code : Word → Prop) (initial : Machine) where
  retire : ∀ (r : Fin 32) (u : Machine),
    RequestEnd.RISCV64.Driver p (childPC base .request_end) l (b.endingAt l (ramView p u) r) (b.answer r).book (b.retire r) (borrow l code) u
  ping : ∀ (j : Nat) (u : Machine),
    RequestStart.RISCV64.Driver p (childPC base .request_start) (pingLayout l) b.ping (pingArgs l j) (borrow l code) u
  start : ∀ (u : Machine),
    LookupStart.RISCV64.Driver p (childPC base .lookup_start) l (b.seedAt l (ramView p u)) b.seed.directory b.refresh (borrow l code) u
  advance : ∀ (k : Fin 4) (u : Machine),
    LookupAdvance.RISCV64.Driver p (childPC base .lookup_advance) (advanceLayout l) (b.advanceAt l (ramView p u) k) (b.row k).book (b.next k) (borrow l code) u

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}

inductive Event where
  | body (xs : List Access)
  | retire (xs : List Access) (ys : List RequestEnd.RISCV64.Event)
  | ping (xs : List Access) (ys : List RequestStart.RISCV64.Event)
  | start (xs : List Access) (ys : List LookupStart.RISCV64.Event)
  | advance (xs : List Access) (ys : List LookupAdvance.RISCV64.Event)

def Event.wrapper : Event → List Access
  | .body xs => xs
  | .retire xs _ => xs
  | .ping xs _ => xs
  | .start xs _ => xs
  | .advance xs _ => xs

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .retire xs ys => xs.length + (ys.map RequestEnd.RISCV64.Event.steps).sum
  | .ping xs ys => xs.length + (ys.map RequestStart.RISCV64.Event.steps).sum
  | .start xs ys => xs.length + (ys.map LookupStart.RISCV64.Event.steps).sum
  | .advance xs ys => xs.length + (ys.map LookupAdvance.RISCV64.Event.steps).sum

def internal : Op → Prop
  | .retire _ | .ping _ | .start | .advance _ => False
  | _ => True

inductive Step (c : Driver p base l i b allocated code initial) : Op → Machine → Event → Machine → Prop where
  | body {s t op xs} (localOp : internal op)
      (path : BodyReplay base (link initial) s xs t)
      (len : xs.length = (localTrace initial base l.scratch.base l.state i op).length) :
      Step c op s (.body xs) t
  | retire (r : Fin 32) {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (localTrace initial base l.scratch.base l.state i (.retire r.val)).length)
      (child : RequestEnd.RISCV64.Execution (c.retire r u) ys t) :
      Step c (.retire r.val) s (.retire xs ys) t
  | ping (j : Nat) {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (localTrace initial base l.scratch.base l.state i (.ping j)).length)
      (child : RequestStart.RISCV64.Execution (c.ping j u) ys t) :
      Step c (.ping j) s (.ping xs ys) t
  | start {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (localTrace initial base l.scratch.base l.state i .start).length)
      (child : LookupStart.RISCV64.Execution (c.start u) ys t) :
      Step c .start s (.start xs ys) t
  | advance (k : Fin 4) {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (localTrace initial base l.scratch.base l.state i (.advance k.val)).length)
      (child : LookupAdvance.RISCV64.Execution (c.advance k u) ys t) :
      Step c (.advance k.val) s (.advance xs ys) t

def Execution (c : Driver p base l i b allocated code initial) := Chain (Step c) (route i allocated) initial

def Reached (c : Driver p base l i b allocated code initial) := RequestDispatch.Prefix (Step c) (route i allocated) initial

variable {c : Driver p base l i b allocated code initial}

theorem local_unique {op : Op} {xs : List Access} {e : Event} (inside : internal op)
    (run : BodyReplay base (link initial) s xs t) (size : xs.length = (localTrace initial base l.scratch.base l.state i op).length)
    (other : Step c op s e u) : e = .body xs ∧ u = t := by
  cases other with
  | body _ replay len =>
    obtain ⟨rfl,rfl⟩ := replay.segment_unique run (len.trans size.symm)
    exact ⟨rfl,rfl⟩
  | _ => exact False.elim inside

theorem steps_bound {es} (run : Execution c es t) :
    es.length ≤ 558 ∧ (es.flatMap Event.wrapper).length ≤ 13392 := by
  have lengths {ops v w fs} (h : Chain (Step c) ops v fs w) :
      (fs.flatMap Event.wrapper).length = (ops.flatMap (localTrace initial base l.scratch.base l.state i)).length := by
    induction h with
    | nil => rfl
    | cons first _ ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,ih]
      cases first <;> exact congrArg (· + _) (by assumption)
  unfold Execution at run
  rw [run.length,lengths run]
  exact ⟨route_size _ _,local_bound initial base l.scratch.base l.state i allocated⟩

end Discv5.Timers.RISCV64
