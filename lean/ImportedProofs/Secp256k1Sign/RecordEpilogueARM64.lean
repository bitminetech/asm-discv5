import ImportedProofs.Secp256k1Sign.RecordRestoreARM64

namespace Discv5.RecordBuild.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode saveCode)
open Crypto.Keccak256.ARM64 (trace)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.Poly1305.ARM64 (run_append)

set_option maxRecDepth 35000
set_option maxHeartbeats 3500000

private theorem decoded_trace (ops : List Instr) (s : State) :
    decodedEvents ops s = trace ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [decodedEvents, trace, ih]

private def restoreView (s : State) : State := s.writeReg64 .sp (s.sp + 1776#64)

private theorem restoreView_top (s : State) : (restoreView s).sp + 336#64 = s.sp + 2112#64 := by
  have same (sp : BitVec 64) : sp + 1776#64 + 336#64 = sp + 2112#64 := by bv_omega
  exact same s.sp

private theorem restoreView_step (s : State) :
    execInstWithSvc noSyscalls (.addSubImm .W64 .ADD .sp .sp 336 false) (restoreView s) = popped s := by
  have same := restoreView_top s
  change s.sp + 1776#64 + 336#64 = s.sp + 2112#64 at same
  simp [restoreView, popped, execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_add,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, same]

/-- The restore trace depends on stack and code placement and the saved return address. -/
theorem exit_observations {s : State} (access : ExitAccess s) :
    decodedEvents leave s = instructionObservation (address .sp .sp 2112) s ::
      (Discv5.Hash.ARM64.returnTrace s.pc (s.sp + 1776#64)
        (s.mem.read64 (s.sp + 2112#64 + 8#64))).drop 1 := by
  let v := restoreView s
  have aligned : ({v with sp := v.sp + 336#64} : State).spAligned = true := by
    change (v.sp + 336#64 &&& 15#64 == 0#64) = true
    rw [restoreView_top s]
    exact beq_iff_eq.mpr access.aligned
  have readable : ∀ i < 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (336 + 8 * i)) 8 = true := by
    intro i hi
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, restoreView_top s]
    exact access.readable ⟨i, hi⟩
  have observed := Discv5.Hash.ARM64.observed_epilogue v aligned readable
  have normal : decodedEvents Discv5.Hash.ARM64.epilogue v =
      instructionObservation (.addSubImm .W64 .ADD .sp .sp 336 false) v ::
      decodedEvents (restoreCode 96) (popped s) := by
    rw [show Discv5.Hash.ARM64.epilogue =
      (.addSubImm .W64 .ADD .sp .sp 336 false) :: restoreCode 96 from rfl, decodedEvents, restoreView_step s]
  have returnReg : (Discv5.Hash.ARM64.reload v).pc = s.mem.read64 (s.sp + 2112#64 + 8#64) := by
    unfold Discv5.Hash.ARM64.reload
    change s.mem.read64 (v.sp + 336#64 + 8#64) = _
    rw [restoreView_top s]
  rw [← decoded_trace, normal, returnReg] at observed
  have sameTail := congrArg (fun xs : List InstructionObservation => xs.drop 1) observed
  change decodedEvents (restoreCode 96) (popped s) = _ at sameTail
  rw [show leave = address .sp .sp 2112 :: restoreCode 96 from rfl, decodedEvents, show execInstWithSvc noSyscalls (address .sp .sp 2112) s = popped s from pop_effect s, sameTail]
  rfl

theorem exit_public {s t : State} (left : ExitAccess s) (right : ExitAccess t)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (link : s.mem.read64 (s.sp + 2120) = t.mem.read64 (t.sp + 2120)) :
    decodedEvents leave s = decodedEvents leave t := by
  have release (u : State) : instructionObservation (address .sp .sp 2112) u =
      observation u.pc (u.pc + 4) u.sp (u.sp + 2112) := by
    unfold instructionObservation
    change observation u.pc (runDecoded [address .sp .sp 2112] u).pc u.sp
      (runDecoded [address .sp .sp 2112] u).sp = _
    rw [pop_effect]
    rfl
  have ra : s.mem.read64 (s.sp + 2112#64 + 8#64) = t.mem.read64 (t.sp + 2112#64 + 8#64) := by
    rw [BitVec.add_assoc,BitVec.add_assoc];exact link
  rw [exit_observations left,exit_observations right,release,release,ra,pc,stack]

end Discv5.RecordBuild.ARM64
