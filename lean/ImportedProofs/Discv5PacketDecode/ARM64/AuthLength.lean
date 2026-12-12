import ImportedProofs.Discv5PacketDecode.ARM64.Compare
import ImportedProofs.Discv5PacketDecode.ARM64.Nonce

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def authLengthOps : List Instr :=
  [.moveWide .W64 .MOVZ .x0 6 0] ++ readBE16Ops .x24 .x26 21#64 22#64 ++
    [.addSubImm .W64 .SUB .x9 .x23 39 false]

def authLengthRegs (s : State) : State :=
  let t := readBE16 ((s.writeReg64 .x0 6#64).advancePC) .x24 .x26 21#64 22#64
  (t.writeReg64 .x9 (s.readReg64 .x23 - 39#64)).advancePC

theorem auth_length_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 260 authLengthOps = true := rfl

theorem auth_length_effect (s : State)
    (read21 : s.mem.canRead (s.readReg64 .x24 + 21#64) 1 = true)
    (read22 : s.mem.canRead (s.readReg64 .x24 + 22#64) 1 = true) :
    runDecoded authLengthOps s = authLengthRegs s := by
  let t := (s.writeReg64 .x0 6#64).advancePC
  have immediate : execute (.moveWide .W64 .MOVZ .x0 6 0) s = t := rfl
  have same : t.readReg64 .x24 = s.readReg64 .x24 := by
    simp [t, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have effect := readBE16_x24_effect t .x26 21#64 22#64
    (by rw [same]; exact read21) (by rw [same]; exact read22)
  have followed (ops : List Instr) (u : State) :
      runDecoded (ops ++ [.addSubImm .W64 .SUB .x9 .x23 39 false]) u =
        execute (.addSubImm .W64 .SUB .x9 .x23 39 false) (runDecoded ops u) := by
    induction ops generalizing u with
    | nil => rfl
    | cons a rest ih => exact ih (execute a u)
  change runDecoded ([.moveWide .W64 .MOVZ .x0 6 0] ++ readBE16Ops .x24 .x26 21#64 22#64 ++
      [.addSubImm .W64 .SUB .x9 .x23 39 false]) s = _
  rw [List.append_assoc]
  change runDecoded (readBE16Ops .x24 .x26 21#64 22#64 ++ [_]) (execute (.moveWide .W64 .MOVZ .x0 6 0) s) = _
  rw [followed]
  rw [immediate, effect]
  simp [authLengthRegs, t, readBE16, execute, execInstWithSvc, execAddSubImm, evalAddSub,
    State.writeReg, State.writeReg64, State.readReg, State.readReg64, State.advancePC, State.setPC,
    RegFile.read, RegFile.write]
  rw [show 18446744073709551576#64 = ~~~(39#64) by decide, addWithCarry64_sub]

def authLengthTrace (pc sp masked : Addr) : List InstructionObservation :=
  [sequential pc sp] ++ readBE16Trace (pc + 4#64) sp masked 21#64 22#64 ++
    [sequential (pc + 16#64) sp]

theorem auth_length_trace (s : State)
    (read21 : s.mem.canRead (s.readReg64 .x24 + 21#64) 1 = true)
    (read22 : s.mem.canRead (s.readReg64 .x24 + 22#64) 1 = true) :
    decodedEvents authLengthOps s = authLengthTrace s.pc s.sp (s.readReg64 .x24) := by
  let t := (s.writeReg64 .x0 6#64).advancePC
  have h := readBE16_x24_effects t .x26 21#64 22#64 read21 read22
  have step : runDecoded [.moveWide .W64 .MOVZ .x0 6 0] s = t := rfl
  have through : runDecoded ([.moveWide .W64 .MOVZ .x0 6 0] ++ readBE16Ops .x24 .x26 21#64 22#64) s =
      runDecoded (readBE16Ops .x24 .x26 21#64 22#64) t := rfl
  unfold authLengthOps authLengthTrace
  rw [decodedEvents_append, decodedEvents_append, through, step, h.1, h.2 (by decide)]
  simp [decodedEvents, instructionObservation, sequential, dataAccesses, t, readBE16,
    State.advancePC, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
    BitVec.add_assoc]
  exact ⟨⟨rfl, rfl⟩, by change s.pc + 16#64 + 4#64 = _; rw [BitVec.add_assoc]; rfl, rfl⟩

theorem auth_length_regs (s : State) :
    let t := authLengthRegs s
    t.pc = s.pc + 20#64 ∧ t.mem = s.mem ∧ t.readReg64 .x0 = 6#64 ∧
    t.readReg64 .x9 = s.readReg64 .x23 - 39#64 ∧
    t.readReg64 .x26 = be16 s.mem (s.readReg64 .x24 + 21#64) (s.readReg64 .x24 + 22#64) ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧ t.sp = s.sp ∧ t.status = s.status := by
  simp [authLengthRegs, readBE16, State.writeReg64, State.readReg64, State.advancePC, State.setPC,
    RegFile.read, RegFile.write, BitVec.add_assoc]

theorem auth_size_be16 {s : State} {clear : List UInt8} (enough : 23 ≤ clear.length)
    (plain : Bytes s.mem (s.readReg64 .x24) clear) :
    (be16 s.mem (s.readReg64 .x24 + 21#64) (s.readReg64 .x24 + 22#64)).toNat = authSize clear := by
  have l21 : 21 < clear.length := by omega
  have l22 : 22 < clear.length := by omega
  have pair : (clear.drop 21).take 2 = [clear[21], clear[22]] := by
    apply List.ext_get (by simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega)
    intro i inside right
    have cases : i = 0 ∨ i = 1 := by simp only [List.length_cons, List.length_nil] at right; omega
    rcases cases with rfl | rfl <;> simp [List.getElem_take, List.getElem_drop]
  have value (a b : BitVec 8) :
      (((a.zeroExtend 64 <<< (8 : Nat)) ||| b.zeroExtend 64)).toNat = 256 * a.toNat + b.toNat := by
    have eq : (a.zeroExtend 64 <<< (8 : Nat)) ||| b.zeroExtend 64 =
        256#64 * a.zeroExtend 64 + b.zeroExtend 64 := by
      rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm 256#64]
      change (((a.setWidth 64 * BitVec.twoPow 64 8) ||| b.setWidth 64)) =
        a.setWidth 64 * BitVec.twoPow 64 8 + b.setWidth 64
      rw [← BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_eq_or_of_and_eq_zero]
      apply BitVec.eq_of_getLsbD_eq
      intro i
      by_cases lo : i < 8
      · simp [BitVec.getLsbD_setWidth, lo]
      · have zero : b.getLsbD i = false := by
          cases bit : b.getLsbD i
          · rfl
          · exact False.elim (lo (BitVec.lt_of_getLsbD bit))
        simp [BitVec.getLsbD_setWidth, lo, zero]
    rw [eq, BitVec.toNat_add, BitVec.toNat_mul]
    change ((256 * (a.setWidth 64).toNat) % 2^64 + (b.setWidth 64).toNat) % 2^64 = _
    rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth_of_le (by decide)]
    have aLt := a.isLt
    have bLt := b.isLt
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [be16, plain 21 l21, plain 22 l22, value, authSize, pair, EthLibPacket.Base.ByteOrder.ofBE_eq_foldl]
  simp only [UInt8.toNat_toBitVec, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]

end Discv5.PacketDecode.ARM64
