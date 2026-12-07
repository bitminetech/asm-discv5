import Reference.Discv5Action

namespace Discv5.Wakeup

def length : Nat := 24
def kind : BitVec 64 := 6

structure Request where
  state : BitVec 8
  deadline : BitVec 64

/-- Zero disables refresh. A request contributes its deadline whenever its
state byte is nonzero, even when the deadline itself is zero. -/
def earliest (ping refresh : BitVec 64) (requests : List Request) : BitVec 64 :=
  let start := if refresh ≠ 0 && refresh < ping then refresh else ping
  requests.foldl (fun time request =>
    if request.state ≠ 0 && request.deadline < time then request.deadline else time) start

structure Record where
  reservation : Action.Reservation
  wakeTime : BitVec 64

def reference (capacity used : Nat) (ping refresh : BitVec 64)
    (requests : List Request) : Option Record :=
  (Action.reference capacity used length kind).map fun reservation =>
    ⟨reservation, earliest ping refresh requests⟩

def Record.byte (record : Record) (index : Nat) : BitVec 8 :=
  if index < Action.actionHeader then record.reservation.byte index
  else Action.littleByte record.wakeTime (index - Action.actionHeader)

end Discv5.Wakeup
