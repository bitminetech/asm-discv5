import ImportedProofs.Discv5OnMessagePacket.Arrival
import ImportedProofs.Discv5OnMessagePacket.Publication
import ImportedProofs.Discv5RequestDispatch.Chain

namespace Discv5.OnMessagePacket

inductive Part (α : Type) where
  | native (ops : List α)
  | session
  | decrypt (index : Nat)
  | dispatch (index : Nat)
  | scan (pass : Pass)
  | create (index : Nat)
  | send (index : Nat) (issue : Bool)

variable {α : Type}

def Part.port : Part α → Option Port
  | .native _ => none
  | .session => some .session
  | .decrypt _ => some .decrypt
  | .dispatch _ => some .dispatch
  | .scan pass => some pass.port
  | .create _ => some .create
  | .send .. => some .send

def Part.localOps : Part α → List α
  | .native ops => ops
  | _ => []

structure Route (α : Type) where
  enter : List α
  call : Port → List α
  key : List α
  tag : List α
  stamp : Nat → List α
  joinHandler : List α
  slot : List α
  leave : List α

def outgoing (i : Input) (j : Nat) (issue : Bool) :=
  if issue then fresh i else i.pending j

namespace Route

variable (r : Route α)

def start : List (Part α) :=
  [.native r.enter,.native (r.call .session),.session,.native r.key]

def decrypt (k : Nat) : List (Part α) :=
  [.native (r.call .decrypt),.decrypt k,.native r.tag]

def dispatch (k : Nat) : List (Part α) :=
  [.native (r.stamp k),.native (r.call .dispatch),.dispatch k,.native r.joinHandler,.native r.leave]

def probe : List (Part α) :=
  [.native (r.call .probe),.scan .probe,.native r.slot]

def allocate : List (Part α) :=
  [.native (r.call .allocate),.scan .allocate]

def create (j : Nat) : List (Part α) :=
  [.native (r.call .create),.create j]

def send (j : Nat) (issue : Bool) : List (Part α) :=
  [.native (r.call .send),.send j issue,.native r.leave]

def finish : Decision → List (Part α)
  | .authenticated k _ => r.dispatch k
  | .reuse j => r.probe ++ r.send j false
  | .create j => r.probe ++ (r.allocate ++ (r.create j ++ r.send j true))

def parts (i : Input) : List (Part α) :=
  r.start ++ match session i with
    | none => r.finish (reference i)
    | some k => r.decrypt k ++ r.finish (reference i)

theorem itinerary_eq (i : Input) : (r.parts i).filterMap Part.port = itinerary i := by
  unfold parts itinerary
  cases session i <;> cases reference i <;>
    simp [start,finish,decrypt,dispatch,probe,allocate,create,send,Part.port,Pass.port]

theorem count (i : Input) : (r.parts i).length ≤ 17 := by
  unfold parts
  cases session i <;> cases reference i <;>
    simp [start,finish,decrypt,dispatch,probe,allocate,create,send]

end Route
end Discv5.OnMessagePacket
