import ImportedProofs.Discv5Timers.Inputs

namespace Discv5.Timers
open RequestDispatch
open SendMessage (Layout)
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open LookupAdvance (lookupArea candidateArea Remaining StateAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input} {i : Input}
  {j : Nat} {k : Fin 4} {m n : Memory} {r : Fin 32}

open LookupAdvance (Unchanged)
open RequestEnd (Writes)

/-- A reference transition acts on portable data. The stack and loaded
    image are tracked separately by the ISA proof. The initial memory
    of each child includes any return link installed by the call. -/
inductive Transition (l : Layout) (code : Word → Prop) (b : Calls) :
    Memory → Action → Memory → Prop where
  | retire {m t} (r : Fin 32)
      (effect : RequestEnd.Outcome l (b.answer r).book (b.retire r) (borrow l code) m t
        (RequestEnd.reference (b.endingAt l m r))) :
      Transition l code b m (.retire r.val (requestAt l m r.val).answered) t
  | nextPing {m t time} (write : Writes l m t [.word (l.state+160) time]) :
      Transition l code b m (.nextPing time) t
  | ping {m t} (j : Nat)
      (effect : RequestStart.Outcome (pingLayout l) (pingArgs l j) b.ping (borrow l code) m t) :
      Transition l code b m (.ping j) t
  | pending {m t} (j : Nat) (time : Word)
      (write : Writes l m t [.byte (node l j+108) 1,.word (node l j+128) time]) :
      Transition l code b m (.pending j time) t
  | nextRefresh {m t time} (write : Writes l m t [.word (l.state+168) time]) :
      Transition l code b m (.nextRefresh time) t
  | refresh {m t}
      (effect : LookupStart.Outcome l (b.seedAt l m) b.seed.directory b.refresh (borrow l code) m t
        (LookupStart.reference (b.seedAt l m))) :
      Transition l code b m .refresh t
  | advance {m t} (k : Fin 4)
      (effect : LookupAdvance.Outcome (advanceLayout l) (b.advanceAt l m k) (b.row k).book
        (b.next k) (borrow l code) m t (LookupAdvance.reference (b.advanceAt l m k))) :
      Transition l code b m (.advance k.val) t

/-- Equality on portable bytes before and after each action accounts
    for stack-only operations, including the x86 return-address push. -/
inductive History (l : Layout) (code : Word → Prop) (b : Calls) (initial : Memory) :
    List Action → Memory → Prop where
  | start : History l code b initial [] initial
  | same {xs m n} (past : History l code b initial xs m) (frame : Unchanged l m n) :
      History l code b initial xs n
  | act {xs m n a} (past : History l code b initial xs m) (change : Transition l code b m a n) :
      History l code b initial (xs ++ [a]) n

def Result (l : Layout) (code : Word → Prop) (b : Calls) (i : Input) (allocated : Bool)
    (initial final : Memory) := History l code b initial (reference i allocated) final

def Readable (l : Layout) (code : Word → Prop) (b : Calls) (i : Input) (allocated : Bool)
    (m : Memory) : Op → Prop
  | .check j => RequestView l i m j
  | .retire j => ∀ r : Fin 32, j = r.val → Retirement l code b i m r
  | .checkPing => m.read64 (l.state+160) = i.nextPing
  | .scan _ => PeerView l i m
  | .ping j => Ping l code b i allocated m j
  | .checkRefresh => m.read64 (l.state+168) = i.nextRefresh
  | .start => Refresh l code b i m
  | .advance j => ∀ k : Fin 4, j = k.val → Advance l code b i m k
  | _ => True

/-- A decoded schedule describes its live inputs at each prefix of the
    reference. No machine states, call success or instruction traces
    enter this condition. -/
def Describes (l : Layout) (code : Word → Prop) (b : Calls) (i : Input) (allocated : Bool)
    (initial : Memory) :=
  ∀ (xs : List Op) op ys, route i allocated = xs ++ op :: ys →
    ∀ m, History l code b initial (xs.filterMap (Op.action i)) m →
      Readable l code b i allocated m op

variable {b : Calls} {a : Bool} {initial t : Memory} {op : Op} {xs : List Op}

def Effect (l : Layout) (code : Word → Prop) (b : Calls) (i : Input)
    (op : Op) (m n : Memory) :=
  match op.action i with
  | none => Unchanged l m n
  | some change => ∃ child, Unchanged l m child ∧ Transition l code b child change n

theorem History.extend (past : History l code b initial (xs.filterMap (Op.action i)) m)
    (step : Effect l code b i op m n) :
    History l code b initial ((xs ++ [op]).filterMap (Op.action i)) n := by
  unfold Effect at step
  rw [List.filterMap_append,List.filterMap_cons]
  cases eq : op.action i with
  | none =>
    rw [eq] at step
    rw [List.filterMap_nil,List.append_nil]
    exact .same past step
  | some change =>
    rw [eq] at step
    obtain ⟨child,stable,hit⟩ := step
    exact .act (.same past stable) hit

theorem Describes.at_call {ys} (desc : Describes l code b i a initial)
    (part : route i a = xs ++ op :: ys)
    (past : History l code b initial (xs.filterMap (Op.action i)) m)
    (link : Unchanged l m n) : Readable l code b i a n op :=
  desc xs op ys part n (.same past link)

theorem retire_effect (link : Unchanged l m n) (h : Retirement l code b i n r)
    (due : (i.request r.val).expired i.now)
    (out : RequestEnd.Outcome l (b.answer r).book (b.retire r) (borrow l code) n t
      (RequestEnd.reference (b.endingAt l n r))) :
    Effect l code b i (.retire r.val) m t := by
  refine ⟨n,link,?_⟩
  change Transition _ _ _ n (.retire r.val (i.request r.val).answered) t
  rw [← h.observed.answer due]
  exact .retire r out

theorem history_result (past : History l code b initial ((route i a).filterMap (Op.action i)) t) :
    Result l code b i a initial t := by
  rw [route_order] at past
  exact past

end Discv5.Timers
