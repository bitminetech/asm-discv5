import ImportedProofs.Discv5ENRDecode.ARM64PointMulRun

namespace Discv5.ENRDecode.ARM64.Check

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1 Crypto.Secp256k1.Verify.ARM64
open Curve (after take_span)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

variable {b : BitVec 64} {s t u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.Secp256k1.Verify (Cell scalarAt scalarSite)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

theorem scalar_prep (s : State) (j : Fin 8) :
    ReplayReady mark known ((scalarEvents j s).map observationAccesses) := by
  apply keccakReadyNoReads
  intro e member
  rcases List.mem_append.mp member with move | call
  · have all : ∀ i : Fin 8, (args (scalarAt i)).all wrapperNoRead = true := by decide +kernel
    exact wrapperNoRead_events (all j) _ e move
  · have all : ∀ i : Fin 8, wrapperNoRead (transfer (scalarSite i)) = true := by decide +kernel
    exact wrapperNoRead_events (ops := [transfer (scalarSite j)]) (by simp [all]) _ e call

theorem scalar {j : Fin 8} {values : Cell → Nat} (p : ScalarPath b j s values es t)
    (left : availableSpan mark known ((scalarAt j).left.address s.sp) 32)
    (right : availableSpan mark known (secondPtr b s.sp (scalarAt j)) 32)
    (table : availableSpan mark known (s.readReg64 .x26) 72) :
    ReplayReady mark known (es.map observationAccesses) ∧
    availableSpan mark (after known es) ((scalarAt j).dst.address s.sp) 32 := by
  cases p with
  | @leaf j s v k leaf =>
    have regs := leaf.start.access.positions
    obtain ⟨r,w⟩ := fieldLeafReady .mul (scalarEntry j s) mark (after known (scalarEvents j s))
      (by rw [regs.lhs]; exact availableSpan_after left _)
      (by rw [regs.rhs]; exact availableSpan_after right _)
      (by
        rw [regs.modulus]
        apply availableSpan_after
        intro i hi
        apply table
        exact Nat.lt_of_lt_of_le hi (by decide))
    rw [regs.output] at w
    unfold after leafTrace
    rw [List.map_append,replayReady_append,replayWritten_append]
    exact ⟨⟨scalar_prep _ _,r⟩,fun i hi _ => w i hi⟩
  | @power s v t power =>
    have regs := power.start.access.positions
    let c := power.start.call.invocation
    have cpu : c.cpu = PointAffine.ARM64.powerView (b + destination .affine) (scalarEntry 1 s) := rfl
    have src : c.cpu.readReg64 .x0 = (scalarAt 1).left.address s.sp := by rw [cpu]; exact regs.lhs
    have exp : c.cpu.readReg64 .x1 = secondPtr b s.sp (scalarAt 1) := by rw [cpu]; exact regs.rhs
    have mod : c.cpu.readReg64 .x2 = s.readReg64 .x26 := by rw [cpu]; exact regs.modulus
    have dst : c.cpu.readReg64 .x3 = (scalarAt 1).dst.address s.sp := by rw [cpu]; exact regs.output
    obtain ⟨r,w⟩ := powInvocationReady c mark (after known (scalarEvents 1 s))
      (by rw [src]; exact availableSpan_after left _)
      (by rw [exp]; exact availableSpan_after right _)
      (by rw [mod]; exact availableSpan_after table _)
    rw [dst] at w
    unfold after PowerStart.trace
    rw [List.map_append,replayReady_append,replayWritten_append]
    exact ⟨⟨scalar_prep _ _,r⟩,fun i hi _ => w i hi⟩

end Discv5.ENRDecode.ARM64.Check
