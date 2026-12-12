import ImportedProofs.Discv5PacketDecode.ARM64.AuthDispatch

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Baseline (Region CallAccess)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Discv5.Copy.ARM64 (size)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def fixedCopyOps (dst src : BitVec 12) (n : BitVec 16) : List Instr :=
  [addImmediate .x0 .x21 dst,
   if src = 0 then moveRegister .x1 .x24 else addImmediate .x1 .x24 src,
   moveImmediate .x2 n]

def fixedCopyArgs (s : State) (dst src : BitVec 12) (n : BitVec 16) : State :=
  (((s.writeReg64 .x0 (s.readReg64 .x21 + dst.zeroExtend 64)).writeReg64 .x1
    (s.readReg64 .x24 + src.zeroExtend 64)).writeReg64 .x2 (n.zeroExtend 64)).setPC (s.pc + 12#64)

set_option linter.unusedSimpArgs false in
theorem fixed_copy_effect (s : State) (dst src : BitVec 12) (n : BitVec 16) :
    runDecoded (fixedCopyOps dst src n) s = fixedCopyArgs s dst src n := by
  unfold fixedCopyOps
  by_cases z : src = 0 <;> first | rw [if_pos z, z] | rw [if_neg z]
  all_goals
    simp [fixedCopyArgs, runDecoded, execute, execInstWithSvc, addImmediate, moveImmediate,
      moveRegister, execAddSubImm, execLogicalShift, execMoveWide, evalAddSub, evalLogical, shiftVal, shift64,
      State.setPC, State.advancePC, State.writeReg, State.readReg, State.writeReg64, State.readReg64, RegFile.read,
      RegFile.write, addWithCarry64_add, BitVec.add_assoc]

def fixedAuthCopyTrace (pc sp target source dest : Addr) (count : Nat) :
    List InstructionObservation :=
  [sequential pc sp, sequential (pc + 4#64) sp, sequential (pc + 8#64) sp] ++
    headerCopyTrace (pc + 12#64) sp target source dest count

set_option linter.unusedSimpArgs false in
theorem fixed_copy_setup_trace (s : State) (dst src : BitVec 12) (n : BitVec 16) :
    decodedEvents (fixedCopyOps dst src n) s =
      [sequential s.pc s.sp, sequential (s.pc + 4#64) s.sp, sequential (s.pc + 8#64) s.sp] := by
  unfold fixedCopyOps
  split
  all_goals
    simp [decodedEvents, instructionObservation, dataAccesses, sequential, execute, execInstWithSvc,
      addImmediate, moveImmediate, moveRegister, execAddSubImm, execLogicalShift, execMoveWide,
      evalAddSub, evalLogical, shiftVal, shift64, State.setPC, State.advancePC, State.writeReg,
      State.readReg, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]

theorem Entry.fixed_auth_copy {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {packet : ByteList} {nodeId : NodeId} {off : Nat} {next : Instr} {trace : List InstructionObservation}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s trace t)
    (pc : t.pc = base + BitVec.ofNat 64 off) (iFit : off + 16 < 644)
    (dst src : BitVec 12) (count : BitVec 16)
    (checked : checkStraightLine (fun addr => program addr calls) off (fixedCopyOps dst src count) = true)
    (decoded : decodeAt (fun addr => program addr calls) (off + 12) =
      some (.bl (copy - (base + BitVec.ofNat 64 (off + 12)))))
    (cont : decodeAt (fun addr => program addr calls) (off + 16) = some next)
    (running : t.status = .Running) (stack : t.sp = localBase s)
    (head : t.readReg64 .x21 = s.readReg64 .x2) (auth : t.readReg64 .x24 = (stackBuffer s).base + 1991#64)
    (srcFit : 1991 + src.toNat + count.toNat ≤ 2560) (dstFit : dst.toNat + count.toNat ≤ 1064) :
    ∃ out events, LinkedExecution (imageAt base copy ctr loadBE calls) t events out ∧
      events.length ≤ 5 * count.toNat + 8 ∧
      CopyResult copy (fixedCopyArgs t dst src count) out
        (regionSlice (stackBuffer s) (1991 + src.toNat) count.toNat) (regionSlice (headerBuffer s) dst.toNat count.toNat) ∧
      events = fixedAuthCopyTrace t.pc t.sp copy ((stackBuffer s).base + BitVec.ofNat 64 (1991 + src.toNat))
        ((headerBuffer s).base + BitVec.ofNat 64 dst.toNat) count.toNat := by
  let u := fixedCopyArgs t dst src count
  have staged := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) checked pc (run.keeps_code entry.wrapperImage)
    (show (runDecoded (fixedCopyOps dst src count) t).status = .Running by rw [fixed_copy_effect]; exact running)
  rw [fixed_copy_effect] at staged
  have pcU : u.pc = base + BitVec.ofNat 64 (off + 12) := by
    change t.pc + 12#64 = _
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  have resume : decodeAt (fun addr => program addr calls) (off + 12 + 4) = some next := by
    simpa only [Nat.add_assoc] using cont
  have args : u.readReg64 .x0 = t.readReg64 .x21 + dst.zeroExtend 64 ∧
      u.readReg64 .x1 = t.readReg64 .x24 + src.zeroExtend 64 ∧
      u.readReg64 .x2 = count.zeroExtend 64 := by
    simp [u, fixedCopyArgs, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  have cursors : u.readReg64 .x0 = (headerBuffer s).base + BitVec.ofNat 64 dst.toNat ∧
      u.readReg64 .x1 = (stackBuffer s).base + BitVec.ofNat 64 (1991 + src.toNat) ∧ size u = count.toNat := by
    rw [args.1, args.2.1, head, auth, BitVec.ofNat_add, BitVec.add_assoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [BitVec.ofNat_toNat]
      rfl
    · rw [BitVec.ofNat_toNat]
    ·
      change (u.readReg64 .x2).toNat = _
      rw [args.2.2]
      exact BitVec.toNat_setWidth_of_le (by decide)
  obtain ⟨out, tail, copied, cost, result, _, exactTrace⟩ := entry.stack_header_copy placed (run.append staged) pcU
    (by omega) decoded resume (show u.status = .Running from running) (show u.sp = localBase s from stack)
    (1991 + src.toNat) dst.toNat count.toNat srcFit dstFit cursors
  refine ⟨out, _, staged.append copied, ?_, result, ?_⟩
  · rw [List.length_append]
    have length : (decodedEvents (fixedCopyOps dst src count) t).length = 3 := rfl
    rw [length]
    omega
  · rw [fixed_copy_setup_trace, exactTrace]
    rfl

theorem CopyResult.returned_from_fixed {base copy : Addr} {s t : State} {srcR dstR : Region}
    {off : Nat} {dst src : BitVec 12} {count : BitVec 16}
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (result : CopyResult copy (fixedCopyArgs s dst src count) t srcR dstR) :
    t.pc = base + BitVec.ofNat 64 (off + 16) := by
  rw [result.returned]
  change s.pc + 12#64 + 4#64 = _
  rw [pc, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end Discv5.PacketDecode.ARM64
