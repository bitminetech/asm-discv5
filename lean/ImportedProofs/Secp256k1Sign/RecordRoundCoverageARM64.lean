import ImportedProofs.Secp256k1Sign.RecordWrapperScopeARM64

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

def RoundEvents.wrapper (e : RoundEvents) :=
  e.setupKey ++ e.setupValue ++ e.step

theorem FieldRun.setup_covered {i e part events}
    (h : FieldRun l base state work x sk i e part s u t events) :
    BlockCovered base state work (setupEvents l part s) := by
  rw [h.setup]
  have slot := metadata_covered (state := state) h.pos.iteration part
  cases part <;> simp (config := {decide := true}) [BlockCovered,DataCovered,covered_add,extent,
      BitVec.add_assoc,observation,startOff,slot]

theorem Round.covered {i e events}
    (h : Round l base state work x sk i e s events t) :
    BlockCovered base state work events.wrapper := by
  cases h with
  | pair key value =>
    have both := key.setup_covered.append value.setup_covered
    apply both.append
    rw [value.advance]
    simp (config := {decide := true}) [BlockCovered,DataCovered,covered_add,extent,
      BitVec.add_assoc,observation]

theorem Rounds.covered {i history}
    (h : Rounds l base state work x sk s i history t) :
    BlockCovered base state work (history.flatMap RoundEvents.wrapper) := by
  induction h with
  | zero => simp [BlockCovered]
  | succ _ _ one ih =>
    rw [List.flatMap_append,List.flatMap_singleton]
    exact ih.append one.covered

end Discv5.RecordBuild.ARM64
