import Reference.Discv5RequestEnd
import Reference.Discv5LookupStart

namespace Discv5.Timers

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

structure Request where
  marker : Byte
  deadline : Word
  received : Byte

structure Peer where
  marker : Byte
  pending : Byte
  check : Word

def Request.expired (r : Request) (now : Word) : Prop :=
  r.marker ≠ 0 ∧ r.deadline.toNat ≤ now.toNat

instance (r : Request) (now : Word) : Decidable (r.expired now) := by
  unfold Request.expired
  infer_instance

def Request.answered (r : Request) : Word := if r.received = 0 then 0 else 1

def Peer.due (p : Peer) (now : Word) : Prop :=
  p.marker = 1 ∧ p.pending = 0 ∧ p.check.toNat ≤ now.toNat

instance (p : Peer) (now : Word) : Decidable (p.due now) := by
  unfold Peer.due
  infer_instance

/-- A slot is observed when reached. A retirement may have changed a later
    slot. The peer table is sampled after the last retirement, and the
    refresh deadline after the optional ping. -/
structure Input where
  now : Word
  request : Nat → Request
  nextPing : Word
  peer : Nat → Peer
  nextRefresh : Word

def earlier (i : Input) (a b : Nat) :=
  (i.peer a).check.toNat < (i.peer b).check.toNat

instance (i : Input) (a b : Nat) : Decidable (earlier i a b) := by
  unfold earlier
  infer_instance

def select (i : Input) (best : Option Nat) (j : Nat) : Option Nat :=
  if (i.peer j).due i.now then
    match best with
    | none => some j
    | some k => if earlier i j k then some j else some k
  else best

def oldest (i : Input) : Nat → Option Nat
  | 0 => none
  | n+1 => select i (oldest i n) n

def pingDue (i : Input) := i.nextPing.toNat ≤ i.now.toNat
def refreshDue (i : Input) := i.nextRefresh ≠ 0 ∧ i.nextRefresh.toNat ≤ i.now.toNat

instance (i : Input) : Decidable (pingDue i) := by unfold pingDue; infer_instance
instance (i : Input) : Decidable (refreshDue i) := by unfold refreshDue; infer_instance

def chosen (i : Input) := if pingDue i then oldest i NodeFind.slotCount else none

inductive Action where
  | retire (slot : Nat) (answered : Word)
  | nextPing (time : Word)
  | ping (slot : Nat)
  | pending (slot : Nat) (recheck : Word)
  | nextRefresh (time : Word)
  | refresh
  | advance (slot : Nat)
  deriving DecidableEq

def retirement (i : Input) (j : Nat) : Option Action :=
  let r := i.request j
  if r.expired i.now then some (.retire j r.answered) else none

/-- Allocation means a nonzero return from RequestStart. An exhausted
    action queue alone need not prevent allocation. -/
def liveness (i : Input) (allocated : Bool) : List Action :=
  if pingDue i then
    .nextPing (i.now + 1000) ::
      match oldest i NodeFind.slotCount with
      | none => []
      | some j => .ping j :: if allocated then [.pending j (i.now + 30000)] else []
  else []

def refresh (i : Input) : List Action :=
  if refreshDue i then [.nextRefresh (i.now + 1800000),.refresh] else []

def reference (i : Input) (allocated : Bool) : List Action :=
  (List.range 32).filterMap (retirement i) ++ liveness i allocated ++
  refresh i ++ (List.range 4).map Action.advance

end Discv5.Timers
