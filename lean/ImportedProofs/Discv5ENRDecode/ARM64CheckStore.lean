import ImportedProofs.Discv5ENRDecode.ARM64CheckCompare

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

open Crypto.ARM64.Imported (instructionObservation addWithCarry64_add dataAccesses)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.Secp256k1.Sign.ARM64 (storeWords)

private theorem pair (s : State) (r a b c d : Reg) :
    let ops := [Instr.stp .W64 a b (.Offset r 0), Instr.stp .W64 c d (.Offset r 16)]
    (decodedEvents ops s).flatMap (fun e => (observationAccesses e).writes) =
      (keccakFrameSpan 0 32).map (s.readReg64 r + ·) := by
  have same : (execInstWithSvc noSyscalls (.stp .W64 a b (.Offset r 0#64)) s).readReg64 r =
      s.readReg64 r := by
    unfold execInstWithSvc execStp
    dsimp only [evalAddrMode]
    repeat' split
    all_goals rfl
  simp [decodedEvents,observationAccesses,instructionObservation,dataAccesses,evalAddrMode,
    accessBytes,keccakFrameSpan,same,BitVec.add_assoc,List.map_map]
  rfl

theorem block {p : BitVec 64} (s : State) (a b c d r : Reg) (front : List Instr)
    (ptr : (runDecoded front s).readReg64 r = p) :
    let ops := front ++ [Instr.stp .W64 a b (.Offset r 0), Instr.stp .W64 c d (.Offset r 16)]
    availableSpan mark (after known (decodedEvents ops s)) p 32 := by
  intro ops j hj _
  have hit := List.mem_map_of_mem (f := (p + ·))
    (List.mem_map_of_mem (f := fun i => 0#64 + BitVec.ofNat 64 i) (List.mem_range.mpr hj))
  change p + (0#64 + BitVec.ofNat 64 j) ∈ (keccakFrameSpan 0 32).map (p + ·) at hit
  rw [BitVec.zero_add,← ptr,← pair _ _ a b c d] at hit
  obtain ⟨e,mem,w⟩ := List.mem_flatMap.mp hit
  rw [ptr] at w
  unfold ops after
  rw [decodedEvents_append]
  exact replayWritten_iff.mpr (.inr ⟨_,List.mem_map_of_mem (List.mem_append_right _ mem),w⟩)

theorem store (s : State) (n : BitVec 12) :
    availableSpan mark (after known (decodedEvents (storeWords n) s)) (s.sp + n.zeroExtend 64) 32 := by
  apply block s .x9 .x10 .x11 .x12 .x15 [addImm .x15 .sp n]
  simp [runDecoded,addImm,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    Reg.x15,addWithCarry64_add,State.advancePC]

theorem one (s : State) :
    availableSpan mark (after known (decodedEvents storeOne s)) (s.sp + 768#64) 32 := by
  apply block s .x9 .xzr .xzr .xzr .x13 (storeOne.take 2)
  simp [storeOne,runDecoded,addImm,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    Reg.x13,Reg.x9,addWithCarry64_add,State.advancePC]

end Discv5.ENRDecode.ARM64.Check
