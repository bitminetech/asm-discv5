import ImportedProofs.Secp256k1Sign.InitCompleteARM64
import ImportedProofs.Secp256k1Sign.InitVisit

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Baseline (Address)

set_option maxRecDepth 48000
set_option maxHeartbeats 4300000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

abbrev Journey := Block → State

def openingAt (s u v : State) : Journey
  | .args .stage => s
  | .call .stage => startCPU s
  | .args .publicKey => u
  | .call .publicKey => atKey u
  | .checkKey => v
  | .rejectKey => runDecoded keyTest v
  | _ => rejectState v

def bodyAt (a : Config) (z : StageStates) : Journey
  | .args .secret => runDecoded keyTest z.front.key
  | .call .secret => atSecret z.front.key
  | .args .decompress => z.front.secret
  | .call .decompress => atExpand z.front.secret
  | .args .hash => z.front.expand
  | .call .hash => atHash z.front.expand
  | .args .reseed => z.front.hash
  | .call .reseed => atSeed z.front.hash a
  | .args .identity => z.front.seed
  | .call .identity => atIdentity z.front.seed
  | .args .publicEntry => z.table.id
  | .call .publicEntry => toPublic z.table.id
  | .args .endpoint => z.table.key
  | .call .endpoint => toEndpoint z.table.key
  | .args .build => z.table.network
  | .call .build => toBuild z.table.network
  | _ => afterBuild z.sign

def tailAt (s u v last : State) : Journey
  | .args .publish => runDecoded status s
  | .call .publish => publishState s
  | .args .clear => u
  | .call .clear => clearState u
  | .ok => v
  | _ => last

def journey (s : State) (a : Config) (z : StageStates) (u v last : State) : Journey :=
  fun b => if beforeKey b then openingAt s z.front.zero z.front.key b
           else if b ∈ body then bodyAt a z b else tailAt (afterBuild z.sign) u v last b

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v last : State} {a : Config} {d : Fn} {z : StageStates} {tr : StageTrace}

inductive Ended (p : LeafPlan f) (s : State) (a : Config) :
    State → State → State → TailTrace → Prop where
  | failed (bad : s.readReg64 .x0 ≠ 0) : Ended p s a s s (runDecoded status s) ⟨[],[]⟩
  | published {u v : State} {xs ys}
      (good : s.readReg64 .x0 = 0)
      (start : Committing f (publishState s) a)
      (copy : CopyLoan p .publish (publishState s))
      (move : CopyRun copy 2096 u xs)
      (next : Clearing f (clearState u) a)
      (zero : ZeroLoan p .clear (clearState u))
      (fill : ZeroRun zero 243296 v ys) :
      Ended p s a u v (runDecoded ok v) ⟨xs,ys⟩

theorem Tail.states {ts} (h : Tail p s a last ts) :
    ∃ u v, Ended p s a u v last ts := by
  cases h with
  | rollback bad => exact ⟨_,_,.failed bad⟩
  | published good start copy move next zero fill =>
    exact ⟨_,_,.published good start copy move next zero fill⟩

inductive Recorded (g : TablePlan p) (label : SeedLabel) (s : State) (a : Config) :
    Journey → ChildTrace → Prop where
  | invalid {u v xs} (run : Refused p s a u v xs) :
    Recorded g label s a (openingAt s u v) (.invalid xs)
  | built {d z u v last tr} (run : Transaction g label s a d z last tr)
      (endpoints : Ended p (afterBuild z.sign) a u v last tr.tail) :
    Recorded g label s a (journey s a z u v last) (.built tr)

theorem ChildRun.record {xs} (h : ChildRun g label s a last xs) :
    ∃ j, Recorded g label s a j xs ∧ j .exit = last := by
  cases h with
  | invalid r => exact ⟨_,.invalid r,rfl⟩
  | built run =>
    obtain ⟨u,v,done⟩ := run.tail.states
    exact ⟨_,.built run done,rfl⟩

theorem Recorded.children {xs j} (h : Recorded g label s a j xs) :
    ChildRun g label s a (j .exit) xs := by
  cases h with
  | invalid r => exact .invalid r
  | built run done => exact .built run

theorem Resources.recorded {b : Config} (h : Resources g label s a) (k : Resources g label t b)
    (pub : Public a b) :
    ∃ j l xs, Recorded g label s a j xs ∧ Recorded g label t b l xs := by
  obtain ⟨u,v,xs,left,right,_⟩ := h.pair k pub
  obtain ⟨j,one,_⟩ := left.record
  obtain ⟨l,two,_⟩ := right.record
  exact ⟨j,l,xs,one,two⟩

end Discv5.Init.ARM64
