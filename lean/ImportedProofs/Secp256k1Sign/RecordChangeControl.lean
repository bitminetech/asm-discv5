import ImportedProofs.Secp256k1Sign.RecordChangeCommit

namespace Discv5.RecordChange

inductive Block where
  | enter | select | endpoint | join | entry | check | increment
  | build | status | emit | done | decrement | restore | exit
  | call (edge : Call)
  deriving DecidableEq

inductive Result where
  | full | failed | published
  deriving DecidableEq

def order : List Block :=
  [.enter,.call .save,.select,.endpoint,.call .endpoint,.join,.entry,.call .entry,.check,
   .increment,.build,.call .build,.status,.emit,.call .emit,.done,.decrement,.restore,
   .call .restore,.exit]

def path (endpoint : Bool) (result : Result) : List Block :=
  [.enter,.call .save,.select] ++
    (if endpoint then [.endpoint,.call .endpoint,.join] else [.entry,.call .entry]) ++
    [.check] ++
    (match result with
     | .full => [.restore,.call .restore]
     | .failed => [.increment,.build,.call .build,.status,.decrement,.restore,.call .restore]
     | .published => [.increment,.build,.call .build,.status,.emit,.call .emit,.done]) ++
    [.exit]

def Block.edge : Block → Option Call
  | .call c => some c
  | _ => none

end Discv5.RecordChange

namespace Discv5.RecordBuild.Change

open Discv5.RecordChange (path Block Result)

def route (x : Input) (req : Request) (sk : Vector UInt8 32) : Result :=
  if full x req.writes then .full
  else if (RecordBuild.reference (next x req.writes) sk).1 = 0 then .published else .failed

def Request.endpoint (r : Request) := decide (r.setter = .endpoint)

theorem path_calls (x : Input) (req : Request) (sk : Vector UInt8 32) :
    (path req.endpoint (route x req sk)).filterMap Block.edge = plan x req sk := by
  unfold plan route
  split
  · cases req <;> rfl
  · split <;> cases req <;> rfl

theorem path_public (x : Input) (req : Request) (sk other : Vector UInt8 32)
    (release : full x req.writes = false →
      (RecordBuild.reference (next x req.writes) sk).1 =
      (RecordBuild.reference (next x req.writes) other).1) :
    path req.endpoint (route x req sk) = path req.endpoint (route x req other) := by
  unfold route
  cases h : full x req.writes with
  | true => rfl
  | false => rw [release h]

theorem path_in_order (endpoint : Bool) (result : Result) :
    (path endpoint result).Sublist RecordChange.order := by
  cases endpoint <;> cases result <;> decide +kernel

end Discv5.RecordBuild.Change
