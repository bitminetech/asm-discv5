import ImportedProofs.Secp256k1Sign.RecordFrameCoverageARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


open Crypto.Baseline (AccessEvent CallAccess)
variable {scope : BorrowScope} {s t u : State} {l : LinkLayout} {base state work : Address}
    {x : Input} {sk : Vector UInt8 32}

def openingTrace (e : OpeningEvents) (fields : List RoundEvents) :=
  e.entry ++ e.tableCheck ++ fields.flatMap RoundEvents.wrapper ++ e.guard

theorem Opening.covered {trace fields e}
    (h : Opening l x sk s trace fields t e)
    (before : BeforeAssets l s) (room : Space (statePtr s) (workPtr s)) :
    BlockCovered s.pc (statePtr s) (workPtr s) (openingTrace e fields) := by
  cases h with
  | @seen v w start run path last result =>
    have ip : w.pc = s.pc + 0x60 := by rw [last.pc,atLoop,Nat.sub_self,if_pos rfl]
    apply BlockCovered.append
    · apply BlockCovered.append _ path.covered
      apply (incoming_covered before start).append
      rw [loop_view before room start run path ip]
      simp (config := {decide := true}) [BlockCovered,DataCovered,covered_add,extent,observation,BitVec.add_assoc]
    · rw [payload_events,ip]
      simp (config := {decide := true}) [BlockCovered,covered_add,extent,observation,BitVec.add_assoc]

def wrapperEvents (obs : WrapperTrace) (fields : List RoundEvents)
    (more : Option ContinuationEvents) (out : State) :=
  openingTrace obs.1 fields ++
    (match obs.2,more with
     | some (sites,store),some (_,_,status,_) => siteTrace sites ++ status ++ closingTrace store
     | _,_ => []) ++ decodedEvents leave out

theorem Observed.covered {link a fpcr tick trace fields more obs}
    {env : BorrowEnvironment scope (fun _ => True)}
    (h : Observed l link a fpcr s x sk env tick t trace fields more obs)
    (before : BeforeAssets l s) (room : Space (statePtr s) (workPtr s)) :
    BlockCovered s.pc (statePtr s) (workPtr s) (wrapperEvents obs fields more t) := by
  cases h with
  | decline _ _ start exit =>
    have empty : BlockCovered s.pc (statePtr s) (workPtr s) [] := by simp [BlockCovered]
    exact ((start.covered before room).append empty).append exit.covered
  | signed front _ _ _ resume _ start last _ exit =>
    exact ((start.covered before room).append
      ((front.covered.append resume.covered).append (last.covered))).append exit.covered

end Discv5.RecordBuild.ARM64
