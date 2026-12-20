import ImportedProofs.Secp256k1Sign.RecordChangeControl
import ImportedProofs.Secp256k1Sign.RecordChangeEvent

namespace Discv5.RecordChange

open Discv5.Baseline (Address)

structure Addresses where
  pc : Address
  sp : Address
  scratch : Address
  event : Address
  state : Address
  back : Address

structure Limits where
  copy : Nat
  entry : Nat
  endpoint : Nat
  build : Nat
  emit : Nat

def Limits.budget (l : Limits) : Call → Nat
  | .save | .restore => l.copy
  | .entry => l.entry
  | .endpoint => l.endpoint
  | .build => l.build
  | .emit => l.emit

def Limits.bound (l : Limits) :=
  l.copy + max l.entry l.endpoint + l.build + max l.emit l.copy

def nestedSteps (cost : Call → Nat) (bs : List Block) :=
  ((bs.filterMap Block.edge).map cost).sum

end Discv5.RecordChange

namespace Discv5.RecordBuild.Change

open Discv5.RecordChange (path nestedSteps Limits Block Result Call)

theorem nested_bound (l : Limits) (cost : Call → Nat) (e : Bool) (r : Result)
    (h : ∀ c ∈ (path e r).filterMap Block.edge, cost c ≤ l.budget c) :
    nestedSteps cost (path e r) ≤ l.bound := by
  unfold Limits.bound
  cases e <;> cases r <;>
    simp [nestedSteps,path,Block.edge,Limits.budget] at * <;> omega

open Discv5.Baseline (Address)

def Release (x : Input) (req : Request) (sk other : Vector UInt8 32) :=
  full x req.writes = false →
    RecordBuild.reference (next x req.writes) sk = RecordBuild.reference (next x req.writes) other

variable {x : Input} {req : Request} {sk other : Vector UInt8 32}

theorem Release.route_eq (same : Release x req sk other) :
    route x req sk = route x req other := by
  unfold route
  cases h : full x req.writes with
  | true => rfl
  | false => rw [same h]

theorem Release.wire_eq (same : Release x req sk other) :
    wire x req.writes sk = wire x req.writes other := by
  unfold wire
  cases h : full x req.writes with
  | true => rfl
  | false => rw [same h]

theorem Release.status (same : Release x req sk other)
    (step : RecordChange.Block.status ∈ path req.endpoint (route x req sk)) :
    (RecordBuild.reference (next x req.writes) sk).1 =
      (RecordBuild.reference (next x req.writes) other).1 := by
  apply congrArg Prod.fst
  apply same
  cases h : full x req.writes with
  | false => rfl
  | true =>
    simp only [route,h,if_true] at step
    cases e : req.endpoint <;> rw [e] at step <;> simp [path] at step

theorem EventData.kind {read : ReadByte} {word : Address → Address} {a : Address}
    (h : EventData read word a req) :
    word (a+8) = if req.endpoint then 4#64 else 5#64 := by
  cases h with
  | entry tag _ _ => rw [tag];rfl
  | endpoint tag fields => rw [tag];cases fields <;> rfl

end Discv5.RecordBuild.Change
