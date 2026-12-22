import ImportedProofs.Discv5ENRDecode.ARM64PointMulSelectAccess

namespace Discv5.ENRDecode.ARM64.PointMul

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointMul Crypto.Secp256k1.PointMul.ARM64
open Curve (after take_span)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

variable {b : BitVec 64} {s t u : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.ChaCha20.ARM64 (execute)

private theorem index_times_eight (bit : Fin 256) :
    ((BitVec.ofNat 64 bit.val >>> 6) <<< 3) = BitVec.ofNat 64 (8 * (bit.val / 64)) := by
  apply BitVec.eq_of_toNat_eq
  have bounded : bit.val < 2 ^ 64 := by have := bit.isLt; omega
  have reduce : bit.val % 18446744073709551616 = bit.val := Nat.mod_eq_of_lt bounded
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.mul_comm, reduce]

private theorem probe {s : State} (bit : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 bit.val)
    (span : availableSpan mark known (s.readReg64 .x20) 32) :
    ReplayReady mark known ((decodedEvents examineBit s).map observationAccesses) := by
  have first : execute (.bitfield .W64 .UBFM .x9 .x21 6 63) s =
      (s.writeReg64 .x9 (BitVec.ofNat 64 bit.val >>> 6)).advancePC := by
    change (s.writeReg64 .x9 (s.readReg64 .x21 >>> 6)).advancePC = _
    rw [counter]
  let i := (s.writeReg64 .x9 (BitVec.ofNat 64 bit.val >>> 6)).advancePC
  have addr : (Arm64.evalAddrMode i (.RegOffset .x20 .x9 .UXTX 3)).1 = scalarAddr s bit := by
    change i.readReg64 .x20 + (i.readReg64 .x9 <<< 3) = _
    simp (config := {decide := true}) [i, scalarAddr, Arm64.Reg.x20, Arm64.Reg.x9,
      index_times_eight]
  apply keccakReadyWithReads
  intro e mem p read marked
  simp only [examineBit,decodedEvents,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact nomatch read
  · unfold execute at first
    rw [first] at read
    change p ∈ (List.range 8).map (fun j =>
      (evalAddrMode i (.RegOffset .x20 .x9 .UXTX 3)).1 + BitVec.ofNat 64 j) at read
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp read
    rw [addr,scalarAddr,BitVec.add_assoc,← BitVec.ofNat_add] at marked ⊢
    exact span _ (by have := List.mem_range.mp hj; have := bit.isLt; omega) marked
  · exact nomatch read

private theorem mask_ready {base : BitVec 64} {s : State} (w : Work base s) (scalar : WithScalar s) (i : Fin 256)
    (pc : s.pc = base + 188#64) (ix : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    SelectInput (masked s) (!(scalarValue s).testBit i.val) := by
  have a := inspect_effect s i ix (scalar.read_word i)
  have b := mask_effect (examined s)
  have first := inspect_replay i pc (w.loaded .main) w.active ix (scalar.read_word i)
  have nextPC : (examined s).pc = base + 200#64 := by rw [show (examined s).pc = _ from a.pc, pc, BitVec.add_assoc]; rfl
  have second := mask_replay nextPC (first.keeps_code (w.loaded .main)) (a.status.trans w.active)
  have work := w.kept (first.append second) (b.stack.trans a.stack) (b.status.trans (a.status.trans w.active))
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) (b.mem.trans a.memory))
  have bit : (masked s).readReg64 .x10 = if !(scalarValue s).testBit i.val then -1#64 else 0#64 := by
    rw [show (masked s).readReg64 .x10 = _ from b.mask, show ((examined s).readReg64 .x10).getLsbD 0 = _ from a.value]
    rfl
  exact select_input work _ b.cursor bit b.alternate

theorem select_access (w : Work b s) (scalar : WithScalar s) (i : Fin 256)
    (pc : s.pc = b + 188#64) (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (d : Data mark known b s) (second : availableSpan mark known (s.sp + 96#64) 96) :
    ReplayReady mark known ((selectRoundEvents s).map observationAccesses) ∧
      (selectRound s).sp = s.sp ∧ (selectRound s).readReg64 .x20 = s.readReg64 .x20 := by
  have result := (select_round w scalar i pc index).2
  have input := mask_ready w scalar i pc index
  have sp : (masked s).sp = s.sp :=
    (mask_effect (examined s)).stack.trans (inspect_effect s i index (scalar.read_word i)).stack
  refine ⟨?_,result.stack,result.scalar⟩
  simp only [selectRoundEvents,List.map_append,replayReady_append]
  exact ⟨⟨⟨probe i index d.scalar,keccakReadyNoReads
    (wrapperNoRead_events (ops := maskCode) (by decide +kernel) _)⟩,
    pointMulSelectReady input 12 (by decide) _ _
      (by rw [sp]; exact availableSpan_after d.acc _)
      (by rw [sp]; exact availableSpan_after second _)⟩,
    keccakReadyNoReads (wrapperNoRead_events (ops := mulLatch) (by decide +kernel) _)⟩

end Discv5.ENRDecode.ARM64.PointMul
