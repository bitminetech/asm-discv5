import ImportedProofs.Discv5PacketDecode.ARM64.Layout
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (frameMem enteredState saveCode enter_code writeWords_outside
  writeWords_canRead read64_eq_of_cells)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def setupOps : List Instr :=
  saveCode 96#64 ++
    [.addSubImm .W64 .SUB .sp .sp 1040 false,
      .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
      .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
      .logicalShift .W64 .ORR .x21 .xzr .x2 .LSL 0,
      .moveWide .W64 .MOVZ .x0 6 0,
      .ldr .W64 .X64 false .x23 (.Offset .x19 16#64)]

theorem setup_decoded (calls : CallWords) :
    ((words calls).take 13).map decode = setupOps.map some := by
  exact (show ((words objectCalls).take 13).map decode = setupOps.map some from by decide +kernel)

def beforeCount (s : State) : State :=
  let framed := (enteredState s 96#64).writeReg64 .sp (localBase s)
  let args := ((framed.writeReg64 .x19 (s.readReg64 .x0)).writeReg64 .x20 (s.readReg64 .x1)).writeReg64
    .x21 (s.readReg64 .x2)
  (args.writeReg64 .x0 6#64).setPC (s.pc + 48#64)

def atSize (s : State) (count : BitVec 64) : State :=
  ((beforeCount s).writeReg64 .x23 count).advancePC

private theorem run_append (front tail : List Instr) (s : State) :
    runDecoded (front ++ tail) s = runDecoded tail (runDecoded front s) := by
  induction front generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih _

set_option linter.unusedSimpArgs false in
private theorem setup_effect (s : State) (aligned : s.spAligned = true)
    (saveAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (readable : (frameMem s 96#64).canRead (s.readReg64 .x0 + 16#64) 8 = true) :
    runDecoded setupOps s = atSize s ((frameMem s 96#64).read64 (s.readReg64 .x0 + 16#64)) := by
  have saved := enter_code s 96#64 aligned saveAligned writable
  unfold setupOps
  rw [run_append, saved]
  let t := enteredState s 96#64
  have allocate : (AddWithCarry64 (s.sp - 96#64) (~~~1040#64) true).1 = localBase s := by
    rw [addWithCarry64_sub, localBase, BitVec.sub_sub]
    rfl
  change
    runDecoded [.ldr .W64 .X64 false .x23 (.Offset .x19 16#64)]
      (runDecoded [
        .addSubImm .W64 .SUB .sp .sp 1040 false,
        .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
        .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
        .logicalShift .W64 .ORR .x21 .xzr .x2 .LSL 0,
        .moveWide .W64 .MOVZ .x0 6 0] t) = _
  have setup :
      runDecoded [
        .addSubImm .W64 .SUB .sp .sp 1040 false,
        .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
        .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
        .logicalShift .W64 .ORR .x21 .xzr .x2 .LSL 0,
        .moveWide .W64 .MOVZ .x0 6 0] t = beforeCount s := by
    change (AddWithCarry64 (s.sp - 96#64) 18446744073709550575#64 true).1 = _ at allocate
    simp (config := {decide := true}) [t, enteredState, beforeCount, runDecoded,
      execInstWithSvc, execAddSubImm, evalAddSub, State.advancePC, State.setPC, State.readReg,
      State.readReg64, State.writeReg64, State.writeReg, execLogicalShift, evalLogical, shiftVal,
      shift64, execMoveWide, State.setMem, RegFile.write, RegFile.read, allocate, BitVec.add_assoc]
  rw [setup]
  have address : (beforeCount s).readReg64 .x19 = s.readReg64 .x0 := by
    simp [beforeCount, enteredState, State.readReg64, State.writeReg64,
      State.setPC, State.setMem, RegFile.read, RegFile.write]
  have read : (beforeCount s).mem.canRead ((beforeCount s).readReg64 .x19 + 16#64) 8 = true := by
    rw [address]
    exact readable
  have step := Discv5.Action.ARM64.load_gpr 0#64 (beforeCount s) 23 19 16#64 read
  change execInstWithSvc noSyscalls (.ldr .W64 .X64 false .x23 (.Offset .x19 16#64)) (beforeCount s) =
    ((beforeCount s).writeReg64 .x23 ((beforeCount s).mem.read64 ((beforeCount s).readReg64 .x19 + 16#64))).advancePC at step
  rw [address] at step
  exact step

theorem save_in_stack (s : State) (available : 2560 ≤ s.sp.toNat) (p : Addr)
    (inside : (saveBuffer s).Contains p) : (stackBuffer s).Contains p := by
  have slice : saveBuffer s = regionSlice (stackBuffer s) 2464 96 := by
    unfold saveBuffer stackBuffer regionSlice stackRegion
    congr 1
    bv_omega
  rw [slice] at inside
  exact regionSlice_inside _ _ _ (Crypto.HMACSHA256.stackRegion_valid _ _ available) (show 2464 + 96 ≤ 2560 by decide) p inside

theorem low_mask (sp : Addr) (aligned : sp.toNat % 16 = 0) : sp &&& 15#64 = 0#64 := by
  apply BitVec.toNat_inj.mp
  change sp.toNat &&& 15 = 0
  rw [show (15 : Nat) = 2^4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

theorem untouched_after_save (s : State) (valid : (saveBuffer s).Valid) (p : Addr)
    (outside : ¬ (saveBuffer s).Contains p) : (frameMem s 96#64).cells p = s.mem.cells p := by
  apply writeWords_outside
  change 96 ≤ (p - (saveBuffer s).base).toNat
  by_contra! near
  exact outside ((address_reconstruct (saveBuffer s).base p) ▸
    caller_region_contains_offset (saveBuffer s) valid _ near)

theorem Entry.setup_grants {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId) :
    s.spAligned = true ∧ (s.sp - 96#64) &&& 15#64 = 0#64 ∧
      (∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) ∧
      (frameMem s 96#64).canRead (s.readReg64 .x0 + 16#64) 8 = true := by
  have headerFits : 24 ≤ packet.size := by
    have minimum := entry.packetLayout.1
    have offsetFits := entry.packetLayout.2.2.1
    omega
  have room : 96 ≤ s.sp.toNat := by have := entry.stackAvailable; omega
  have saveValid := stackRegion_valid s.sp 96 room
  have saveAlign := stackRegion_aligned s.sp 96 entry.stackAligned (by decide) room
  have rd := caller_region_read s.mem (inputBuffer s packet.size) entry.packetAccess.valid
    entry.packetAccess.bytes 16 8 headerFits
  have write (i : Fin 12) : s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    caller_region_write s.mem (saveBuffer s) saveValid
      (fun p h => entry.stackAccess.writes p (save_in_stack s entry.stackAvailable p h))
      (8 * i.val) 8 (by have := i.isLt; change 8 * i.val + 8 ≤ 96; omega)
  exact ⟨beq_iff_eq.mpr (low_mask s.sp entry.stackAligned), low_mask _ saveAlign, write,
    writeWords_canRead _ _ _ _ _ _ rd⟩

theorem Entry.setup {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId}
    (entry : Entry base copy ctr loadBE calls s packet nodeId) :
    runDecoded setupOps s = atSize s (BitVec.ofNat 64 packet.bytes.size) := by
  have saveValid : (saveBuffer s).Valid := Crypto.HMACSHA256.stackRegion_valid s.sp 96 (by have := entry.stackAvailable; omega)
  obtain ⟨aligned, saveAligned, write, read⟩ := entry.setup_grants
  rw [setup_effect s aligned saveAligned write read]
  congr 1
  rw [← entry.packetEncoding.count]
  apply read64_eq_of_cells
  intro i
  apply untouched_after_save s saveValid
  intro touched
  have packetFit : 24 ≤ packet.size := Nat.le_trans entry.packetLayout.1 entry.packetLayout.2.2.1
  have within := caller_region_contains_offset (inputBuffer s packet.size) entry.packetAccess.valid
    (16 + i.val) (by change 16 + i.val < packet.size; have := i.isLt; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at within
  exact entry.exclusive _ (.inr (save_in_stack s entry.stackAvailable _ touched)) (.inl within)

end Discv5.PacketDecode.ARM64
