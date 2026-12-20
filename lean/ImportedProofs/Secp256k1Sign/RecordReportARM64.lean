import ImportedProofs.Secp256k1Sign.RecordSafetyARM64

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
abbrev FieldEvent := Address × Option Address × Option Address
abbrev TailReport := List RLPHeader.ARM64.Access × List FieldEvent × List Observation × Nat × List Observation
abbrev Continued := FrontEvents × List InstructionObservation × List InstructionObservation × Option TailReport

/-- The instruction and data observations, including all nested calls. Only the
signature scratch write values are removed from the encoder trace. -/
structure Report where
  sequence : List RLPUInt.ARM64.Access
  rounds : List RoundEvents
  calls : Option Continued
  wrapper : WrapperTrace
  exit : List InstructionObservation
  steps : Nat

def report (trace : List RLPUInt.ARM64.Access) (fields : List RoundEvents)
    (more : Option ContinuationEvents) (obs : WrapperTrace) (v : State) : Report :=
  ⟨trace,fields,more.map observeMore,obs,decodedEvents leave v,ticks trace fields more⟩

theorem tail_ticks_public {a b : Option TailEvents}
    (same : a.map TailEvents.observe = b.map TailEvents.observe) : tailTicks a = tailTicks b := by
  cases a <;> cases b <;> simp only [Option.map_none,Option.map_some,Option.some.injEq] at same <;>
    try contradiction
  · rfl
  case some.some a b =>
    simp only [TailEvents.observe, Prod.mk.injEq] at same
    obtain ⟨header,sig,body,size,store⟩ := same
    have fields := congrArg List.length sig
    simp only [List.length_map] at fields
    simp only [tailTicks,tailCalls,header,fields,body,size,store]

theorem report_public {a b : Option ContinuationEvents} {v w : State}
    (same : a.map observeMore = b.map observeMore)
    (exit : decodedEvents leave v = decodedEvents leave w)
    (trace fields obs) : report trace fields a obs v = report trace fields b obs w := by
  have steps : ticks trace fields a = ticks trace fields b := by
    cases a <;> cases b <;> simp only [Option.map_none,Option.map_some,Option.some.injEq] at same <;>
      try contradiction
    · rfl
    case some.some left right =>
      obtain ⟨e,k,j,z⟩ := left
      obtain ⟨e',k',j',z'⟩ := right
      simp only [observeMore,Prod.mk.injEq] at same
      obtain ⟨rfl,rfl,rfl,tail⟩ := same
      simp only [ticks,tail_ticks_public tail]
  simp only [report,exit,same,steps]

theorem Observed.first_return {scope : BorrowScope} {l : LinkLayout} {link : HashLink}
    {a : Authority} {s v : State} {x : Input} {sk : Vector UInt8 32} {fpcr : BitVec 32} {tick : Nat}
    {env : BorrowEnvironment scope (fun _ => True)} {trace fields more obs}
    (h : Observed l link a fpcr s x sk env tick v trace fields more obs)
    (loan : Loans l link scope a s x sk) (outside : ¬scope.protected (s.readReg64 .lr)) :
    (runDecoded leave v).pc = s.readReg64 .lr ∧
    ∀ e ∈ accesses trace fields more obs v, ¬ e.reads (s.readReg64 .lr) :=
  ⟨(h.guarantees loan.resources).2.1.1.pc, fun e mem read => outside ((h.safe loan e mem).1 _ read)⟩

end Discv5.RecordBuild.ARM64
