import ImportedProofs.Secp256k1Sign.RecordSafetyX86_64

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
abbrev FieldEvent := Address × Nat × Option (Address × Nat) × Option Address
abbrev TailReport := List RLPHeader.X86_64.Access × List FieldEvent × List Observation × Nat × List Observation
abbrev Continued := FrontEvents × List Event × List Event × Option TailReport

/-- The instruction and data observations, including all nested calls. Only the
signature scratch write values are removed from the encoder trace. -/
structure Report where
  sequence : List RLPUInt.X86_64.Access
  rounds : List RoundEvents
  calls : Option Continued
  wrapper : WrapperTrace
  exit : List Event
  steps : Nat

def report (trace : List RLPUInt.X86_64.Access) (fields : List RoundEvents)
    (more : Option ContinuationEvents) (obs : WrapperTrace) (v : Cpu) : Report :=
  ⟨trace,fields,more.map observeMore,obs,parentTrace leave v,ticks trace fields more⟩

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

theorem report_public {a b : Option ContinuationEvents} {v w : Cpu}
    (same : a.map observeMore = b.map observeMore)
    (exit : parentTrace leave v = parentTrace leave w)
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
    {a : Authority} {s v : Cpu} {x : Input} {sk : Vector UInt8 32} {tick : Nat}
    {env : Environment scope} {trace fields more obs}
    (h : Observed l link a s x sk env tick v trace fields more obs)
    (loan : Loans l link scope a s x sk) (outside : ¬scope.protected (returnPC s)) :
    (execute leave v).rip = returnPC s ∧
    ∀ e ∈ accesses trace fields more obs v, ¬ e.reads (returnPC s) :=
  ⟨(h.guarantees loan.resources).2.1.1.pc, fun e mem read => outside ((h.safe loan e mem).1 _ read)⟩

end Discv5.RecordBuild.X86_64
