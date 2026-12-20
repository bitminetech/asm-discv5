import ImportedProofs.Secp256k1Sign.RecordFrameCoverageX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


open Crypto.Baseline (AccessEvent CallAccess)
variable {scope : BorrowScope} {s t u : Cpu} {l : LinkLayout} {base state work : Address}
    {x : Input} {sk : Vector UInt8 32}
open Crypto.Poly1305.X86_64 (move)

def openingTrace (e : OpeningEvents) (fields : List RoundEvents) :=
  e.entry ++ e.tableCheck ++ fields.flatMap RoundEvents.wrapper ++ e.guard

theorem Opening.covered {a trace fields e}
    (h : Opening a l x sk s trace fields t e)
    (before : BeforeAssets a l s) :
    BlockCovered s.rip (statePtr s) (workPtr s) (openingTrace e fields) := by
  cases h with
  | @seen v w start run path last result =>
    apply BlockCovered.append
    · apply BlockCovered.append _ path.covered
      apply (incoming_covered before).append
      rw [loop_view before start run path]
      simp (config := {decide := true}) [BlockCovered,DataCovered,covered_add,extent,initIndex,compareCount,BitVec.add_assoc]
    · rw [payload_events _ last.live,last.atPC]
      simp (config := {decide := true}) [BlockCovered,covered_add,extent,move,BitVec.add_assoc]

def wrapperEvents (obs : WrapperTrace) (fields : List RoundEvents)
    (more : Option ContinuationEvents) (out : Cpu) :=
  openingTrace obs.1 fields ++
    (match obs.2,more with
     | some (sites,store),some (_,_,status,_) => siteTrace sites ++ status ++ closingTrace store
     | _,_ => []) ++ parentTrace leave out

theorem Observed.covered {link a tick trace fields more obs}
    {env : Environment scope}
    (h : Observed l link a s x sk env tick t trace fields more obs)
    (before : BeforeAssets a l s) :
    BlockCovered s.rip (statePtr s) (workPtr s) (wrapperEvents obs fields more t) := by
  cases h with
  | decline _ _ start exit =>
    have empty : BlockCovered s.rip (statePtr s) (workPtr s) [] := by simp [BlockCovered]
    exact ((start.covered before).append empty).append exit.covered
  | signed front _ resume _ start last _ exit =>
    exact ((start.covered before).append
      ((front.covered.append resume.covered).append (last.covered before.exit))).append exit.covered

end Discv5.RecordBuild.X86_64
