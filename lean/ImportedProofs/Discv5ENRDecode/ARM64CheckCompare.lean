import ImportedProofs.Discv5ENRDecode.ARM64CheckScalars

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

open Crypto.Secp256k1.Sign.ARM64 (fetchWords loadOrder reduction fetch_effect)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.ARM64.Imported (addWithCarry64_add)

theorem no_reads {ops : List Instr} (s : State) (valid : ops.all wrapperNoRead = true) :
    ReplayReady mark known ((decodedEvents ops s).map observationAccesses) :=
  keccakReadyNoReads (wrapperNoRead_events valid _)

theorem load_order (s : State) (span : availableSpan mark known (s.readReg64 .x26) 32) :
    ReplayReady mark known ((decodedEvents reduction s).map observationAccesses) := by
  have load : ReplayReady mark known ((decodedEvents loadOrder s).map observationAccesses) :=
    Curve.readyFromSpan _ _ _ _ (Curve.pairedReadSpan s .x26 .x13 .x14 .x15 .x16 26 rfl (by decide)) span
  rw [reduction,List.append_assoc,decodedEvents_append,List.map_append,replayReady_append]
  exact ⟨load,no_reads _ (by decide +kernel)⟩

private theorem add_sp (s : State) (n : BitVec 12) :
    (runDecoded [addImm .x15 .sp n] s).readReg64 .x15 = s.sp + n.zeroExtend 64 := by
  simp [runDecoded,addImm,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    Reg.x15,addWithCarry64_add,State.advancePC]

theorem fetch_x (s : State) (span : availableSpan mark known (s.sp + 480#64) 32) :
    ReplayReady mark known ((decodedEvents (fetchWords 480) s).map observationAccesses) := by
  let first := [addImm .x15 .sp 480]
  let next := runDecoded first s
  rw [show fetchWords 480 = first ++ (fetchWords 480).drop 1 from rfl,
    decodedEvents_append,List.map_append,replayReady_append]
  refine ⟨no_reads _ (by decide +kernel),?_⟩
  exact Curve.readyFromSpan _ _ _ _ (Curve.pairedReadSpan next .x15 .x9 .x10 .x11 .x12 15 rfl (by decide))
    (by rw [show next.readReg64 .x15 = _ from add_sp s 480]; exact availableSpan_after span _)

theorem compare_r (s : State) (span : availableSpan mark known (s.sp + 544#64) 32) :
    ReplayReady mark known ((decodedEvents compareR s).map observationAccesses) := by
  let first := [addImm .x15 .sp 544]
  let next := runDecoded first s
  rw [show compareR = first ++ (compareR.drop 1).take 2 ++ compareR.drop 3 from rfl,
    decodedEvents_append,decodedEvents_append,List.map_append,List.map_append,replayReady_append,replayReady_append]
  refine ⟨⟨no_reads _ (by decide +kernel),?_⟩,no_reads _ (by decide +kernel)⟩
  exact Curve.readyFromSpan _ _ _ _ (Curve.pairedReadSpan next .x15 .x13 .x14 .x15 .x16 15 rfl (by decide))
    (by rw [show next.readReg64 .x15 = _ from add_sp s 544]; exact availableSpan_after span _)

theorem check_x (h : CompareStart b s)
    (x : availableSpan mark known (s.sp + 480#64) 32)
    (r : availableSpan mark known (s.sp + 544#64) 32)
    (pool : availableSpan mark known (s.readReg64 .x26) 32) :
    ReplayReady mark known ((decodedEvents checkX s).map observationAccesses) := by
  have saved := (fetch_effect s 480 (h.context.read_slot 480 (by decide))).2
  rw [checkX,decodedEvents_append,decodedEvents_append,List.map_append,List.map_append,
    replayReady_append,replayReady_append]
  refine ⟨⟨fetch_x _ x,load_order _ ?_⟩,compare_r _ ?_⟩
  · rw [show (runDecoded (fetchWords 480) s).readReg64 .x26 = _ from saved.saved 26 (by decide) (by decide)]
    exact availableSpan_after pool _
  · rw [show (runDecoded (fetchWords 480 ++ reduction) s).sp = s.sp from h.reduced.stack]
    exact availableSpan_after r _

theorem arithmetic {e r k q} (z : Site b v) (path : ArithmeticPath b s e r k q es t)
    (d : PreparedData mark known b s) : ReplayReady mark known (es.map observationAccesses) := by
  cases path with
  | @done u tr body start _ =>
    obtain ⟨ok,sp,x⟩ := calculation z body d
    have addr : u.readReg64 .x26 = s.readReg64 .x26 := by
      cases body with
      | run _ _ result => exact result.pool
    rw [List.map_append,replayReady_append]
    refine ⟨ok,check_x start ?_ ?_ ?_⟩
    · rw [sp]; exact x
    · rw [sp]; exact availableSpan_after (d.words .r (by decide)) _
    · rw [addr,d.pool]
      have part := take_span d.table 104 32 (by decide)
      rw [primePool,BitVec.add_assoc] at part
      exact availableSpan_after part _

end Discv5.ENRDecode.ARM64.Check
