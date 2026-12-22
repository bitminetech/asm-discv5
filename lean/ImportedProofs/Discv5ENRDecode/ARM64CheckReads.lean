import ImportedProofs.Discv5ENRDecode.ARM64CheckLiteral

namespace Discv5.ENRDecode.ARM64.Check

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1 Crypto.Secp256k1.Verify.ARM64
open Discv5.IDVerify.Supplier.ARM64
open Curve (after take_span)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

variable {b : BitVec 64} {s t u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.Secp256k1.Sign.ARM64 (loadOrder)

theorem input (s : State) (j : Source) (span : availableSpan mark known (s.readReg64 j.base) 32) :
    ReplayReady mark known ((decodedEvents (loadInput j) s).map observationAccesses) := by
  rw [show loadInput j = (loadInput j).take 2 ++ (loadInput j).drop 2 by cases j <;> rfl,
    decodedEvents_append,List.map_append,replayReady_append]
  refine ⟨?_,no_reads _ (by cases j <;> decide +kernel)⟩
  cases j
  · exact Curve.readyFromSpan _ _ _ _ (Curve.pairedReadSpan s .x21 .x12 .x11 .x10 .x9 21 rfl (by decide)) span
  · exact Curve.readyFromSpan _ _ _ _ (Curve.pairedReadSpan s .x20 .x12 .x11 .x10 .x9 20 rfl (by decide)) span
  · exact Curve.readyFromSpan _ _ _ _ (Curve.pairedReadSpan s .x15 .x12 .x11 .x10 .x9 15 rfl (by decide)) span

theorem bound_r (s : State) (span : availableSpan mark known (s.readReg64 .x26) 32) :
    ReplayReady mark known ((decodedEvents boundR s).map observationAccesses) := by
  rw [boundR,List.append_assoc,decodedEvents_append,List.map_append,replayReady_append]
  exact ⟨Curve.readyFromSpan _ _ _ _ (Curve.pairedReadSpan s .x26 .x13 .x14 .x15 .x16 26 rfl (by decide)) span,
    no_reads _ (by decide +kernel)⟩

theorem bound_s {d q} (h : Scan b d q 1 196 s) (table : availableSpan mark known (primePool b) 464) :
    ReplayReady mark known ((decodedEvents boundS s).map observationAccesses) := by
  let first := [Instr.adr false .x17 4924]
  let next := runDecoded first s
  rw [boundS,List.append_assoc,decodedEvents_append,List.map_append,replayReady_append]
  refine ⟨?_,no_reads _ (by decide +kernel)⟩
  rw [show loadHalf = first ++ loadHalf.drop 1 from rfl,decodedEvents_append,List.map_append,replayReady_append]
  refine ⟨no_reads _ (by decide +kernel),?_⟩
  have adr : next.readReg64 .x17 = s.pc + 4924#64 := rfl
  have part := take_span table 432 32 (by decide)
  rw [primePool,BitVec.add_assoc] at part
  exact Curve.readyFromSpan _ _ _ _ (Curve.pairedReadSpan next .x17 .x13 .x14 .x15 .x16 17 rfl (by decide))
    (by rw [adr,h.pc,BitVec.add_assoc]; exact availableSpan_after part _)

end Discv5.ENRDecode.ARM64.Check
