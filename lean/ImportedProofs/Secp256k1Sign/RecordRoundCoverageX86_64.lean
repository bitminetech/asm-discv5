import ImportedProofs.Secp256k1Sign.RecordWrapperScopeX86_64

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

def RoundEvents.wrapper (e : RoundEvents) :=
  e.test ++ e.offset ++ e.setupKey ++ e.setupValue ++ e.step

theorem FieldRun.setup_covered {auth i e part events}
    (h : FieldRun auth l base state work x sk i e part s u t events) :
    BlockCovered base state work (setupEvents l part s) := by
  rw [h.setup]
  have slot := metadata_covered (state := state) h.pos.iteration part
  cases part <;> simp (config := {decide := true}) [BlockCovered,DataCovered,covered_self,covered_add,extent,
      BitVec.add_assoc,Crypto.Poly1305.X86_64.move,branch,argsOffset,Part.edge,site,slot]

theorem Round.covered {auth i e events}
    (h : Round auth l base state work x sk i e s events t) :
    BlockCovered base state work events.wrapper := by
  cases h with
  | pair start pc key value =>
    have both := key.setup_covered.append value.setup_covered
    have live := Crypto.Poly1305.X86_64.execute_live_before locate (execute gate s) key.live
    simp only [RoundEvents.wrapper,List.append_assoc]
    apply BlockCovered.append
    · rw [gate_events start.live,start.atPC,start.stateReg]
      simp (config := {decide := true}) [BlockCovered,DataCovered,covered_add,extent,
      BitVec.add_assoc,compareCount]
    apply BlockCovered.append
    · rw [locate_events live,pc]
      simp (config := {decide := true}) [BlockCovered,DataCovered,covered_add,extent,
      BitVec.add_assoc,scaleSlot]
    apply key.setup_covered.append
    apply value.setup_covered.append
    rw [advance_events value.next.live,value.next.atPC]
    simp (config := {decide := true}) [BlockCovered,DataCovered,covered_add,extent,
      BitVec.add_assoc,resume,Part.edge,site]

theorem Rounds.covered {auth i history}
    (h : Rounds auth l base state work x sk s i history t) :
    BlockCovered base state work (history.flatMap RoundEvents.wrapper) := by
  induction h with
  | zero => simp [BlockCovered]
  | succ _ _ one ih =>
    rw [List.flatMap_append,List.flatMap_singleton]
    exact ih.append one.covered

end Discv5.RecordBuild.X86_64
