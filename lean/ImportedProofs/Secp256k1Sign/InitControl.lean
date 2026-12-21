import Models.Discv5Init
import ImportedProofs.Secp256k1Sign.InitPublic

namespace Discv5.Init

inductive Block where
  | args (edge : Edge)
  | call (edge : Edge)
  | checkKey | rejectKey | checkBuild | ok | exit
  deriving DecidableEq, Repr

inductive Route where
  | invalid | failed | published
  deriving DecidableEq, Repr

def route (c : Config) : Route :=
  if c.scalar.isSome then
    if (reference c).1 = 0 then .published else .failed
  else .invalid

def opening : List Block :=
  [.args .stage,.call .stage,.args .publicKey,.call .publicKey,.checkKey]

def body : List Block :=
  [.args .secret,.call .secret,.args .decompress,.call .decompress,
   .args .hash,.call .hash,.args .reseed,.call .reseed,
   .args .identity,.call .identity,.args .publicEntry,.call .publicEntry,
   .args .endpoint,.call .endpoint,.args .build,.call .build,.checkBuild]

def publication : List Block :=
  [.args .publish,.call .publish,.args .clear,.call .clear,.ok]

def order := opening ++ [.rejectKey] ++ body ++ publication ++ [.exit]

def path : Route → List Block
  | .invalid => opening ++ [.rejectKey,.exit]
  | .failed => opening ++ body ++ [.exit]
  | .published => opening ++ body ++ publication ++ [.exit]

def Block.edge : Block → Option Edge
  | .call e => some e
  | _ => none

def calls : Route → List Edge
  | .invalid => [.stage,.publicKey]
  | .failed => edges.take 10
  | .published => edges

theorem path_calls (r : Route) : (path r).filterMap Block.edge = calls r := by
  cases r <;> rfl

theorem path_inside (r : Route) : (path r).Sublist order := by
  cases r <;> decide +kernel

theorem all_blocks (b : Block) : b ∈ order := by
  cases b <;> first | decide +kernel | rename_i edge; cases edge <;> decide +kernel

theorem route_public {a b : Config} (pub : Public a b) :
    route a = route b := by
  rw [route,route,pub.validity,pub.status]

theorem route_rejected {a : Config} (invalid : a.scalar = none) :
    route a = .invalid := by rw [route,invalid]; rfl

theorem route_build {a : Config} {d : EthLibIdentity.Cryptography.Secp256k1.Fn}
    (valid : a.scalar = some d) :
    route a = if (RecordBuild.reference (a.record d) a.key).1 = 0 then .published else .failed := by
  rw [route,valid,link valid]
  rfl

end Discv5.Init
