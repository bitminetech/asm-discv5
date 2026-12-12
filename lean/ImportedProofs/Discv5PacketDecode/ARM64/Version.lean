import ImportedProofs.Discv5PacketDecode.ARM64.Protocol

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def byte (dest addr : Reg) (off : Addr) : Instr := .ldr .W32 .B8 false dest (.Offset addr off)

def be16 (m : Memory) (a b : Addr) : Addr :=
  ((m.read8 a).zeroExtend 64 <<< (8 : Nat)) ||| (m.read8 b).zeroExtend 64

def readBE16Ops (base dest : Reg) (hi lo : Addr) : List Instr :=
  [byte .x9 base hi, byte .x10 base lo, .logicalShift .W32 .ORR dest .x10 .x9 .LSL 8]

def readBE16 (s : State) (base dest : Reg) (hi lo : Addr) : State :=
  let h := s.readReg64 base + hi
  let l := s.readReg64 base + lo
  let u := (s.writeReg64 .x9 ((s.mem.read8 h).zeroExtend 64)).writeReg64 .x10 ((s.mem.read8 l).zeroExtend 64)
  (u.writeReg64 dest (be16 s.mem h l)).setPC (s.pc + 12#64)

theorem byte_effect (s : State) (dest base : Reg) (off : Addr) (notSP : base ≠ .sp)
    (read : s.mem.canRead (s.readReg64 base + off) 1 = true) :
    execute (byte dest base off) s =
      (s.writeReg64 dest ((s.mem.read8 (s.readReg64 base + off)).zeroExtend 64)).advancePC := by
  change (if !checkAddrSPAligned s (.Offset base off) then _ else
    if !s.mem.canRead (s.readReg64 base + off) 1 then _ else _) = _
  simp [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, read, State.writeReg, Memory.readSized, BitVec.zeroExtend,
    BitVec.setWidth_setWidth_of_le]

private theorem orBytes (high low : BitVec 8) :
    ((low.setWidth 64) ||| ((high.setWidth 32 <<< (8 : Nat)).setWidth 64)) =
      ((high.setWidth 64 <<< (8 : Nat)) ||| low.setWidth 64) := by
  rw [BitVec.or_comm (low.setWidth 64)]
  have shifted : ((high.setWidth 32 <<< (8 : Nat)).setWidth 64) = high.setWidth 64 <<< (8 : Nat) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    by_cases lowBit : i < 8
    · simp [BitVec.getLsbD_setWidth, lowBit]
    · by_cases inWidth : i < 32
      · have wide : i < 64 := by omega
        simp [lowBit, inWidth, wide]
      · have zero : high.getLsbD (i - 8) = false := by
          cases bit : high.getLsbD (i - 8)
          · rfl
          · have := BitVec.lt_of_getLsbD bit
            omega
        simp [BitVec.getLsbD_setWidth, lowBit, inWidth, zero]
  rw [shifted]

def readBE16Trace (pc sp addr hi lo : Addr) : List InstructionObservation :=
  [sequential pc sp [⟨false, addr + hi, 1⟩],
   sequential (pc + 4#64) sp [⟨false, addr + lo, 1⟩], sequential (pc + 8#64) sp]

set_option linter.unusedSimpArgs false in
theorem readBE16_x24_effects (s : State) (dest : Reg) (hi lo : Addr)
    (readHi : s.mem.canRead (s.readReg64 .x24 + hi) 1 = true)
    (readLo : s.mem.canRead (s.readReg64 .x24 + lo) 1 = true) :
    runDecoded (readBE16Ops .x24 dest hi lo) s = readBE16 s .x24 dest hi lo ∧
      (dest ≠ .sp → decodedEvents (readBE16Ops .x24 dest hi lo) s = readBE16Trace s.pc s.sp (s.readReg64 .x24) hi lo) := by
  let h := s.mem.read8 (s.readReg64 .x24 + hi)
  let l := s.mem.read8 (s.readReg64 .x24 + lo)
  let t := (s.writeReg64 .x9 (h.zeroExtend 64)).advancePC
  let u := (t.writeReg64 .x10 (l.zeroExtend 64)).advancePC
  have first : execute (byte .x9 .x24 hi) s = t := byte_effect s .x9 .x24 hi (by decide) readHi
  have addr : t.readReg64 .x24 = s.readReg64 .x24 := by
    simp [t, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have second : execute (byte .x10 .x24 lo) t = u := by
    rw [byte_effect t .x10 .x24 lo (by decide) (by rwa [addr]), addr]
    rfl
  have combine : execute (.logicalShift .W32 .ORR dest .x10 .x9 .LSL 8) u = readBE16 s .x24 dest hi lo := by
    simp [execute, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift32, u, t,
      readBE16, be16, h, l, State.advancePC, State.setPC, State.readReg, State.readReg32, State.readReg64,
      State.writeReg, State.writeReg64, RegFile.read, RegFile.write, BitVec.truncate, BitVec.zeroExtend,
      BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
    rw [orBytes]
    all_goals exact ⟨rfl, rfl⟩
  constructor
  · change execute (.logicalShift .W32 .ORR dest .x10 .x9 .LSL 8)
      (execute (byte .x10 .x24 lo) (execute (byte .x9 .x24 hi) s)) = _
    rw [first, second, combine]
  · intro notSP
    simp only [readBE16Ops, decodedEvents, instructionObservation, show execInstWithSvc noSyscalls = execute from rfl,
      first, second, combine]
    simp [readBE16Trace, sequential, dataAccesses, byte, evalAddrMode, MemWidth.bytes, t, u, readBE16,
      State.advancePC, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
      BitVec.add_assoc]

theorem readBE16_x24_effect (s : State) (dest : Reg) (hi lo : Addr)
    (readHi : s.mem.canRead (s.readReg64 .x24 + hi) 1 = true)
    (readLo : s.mem.canRead (s.readReg64 .x24 + lo) 1 = true) :
    runDecoded (readBE16Ops .x24 dest hi lo) s = readBE16 s .x24 dest hi lo :=
  (readBE16_x24_effects s dest hi lo readHi readLo).1

def versionOps : List Instr := readBE16Ops .x24 .x9 6#64 7#64

def versionRead (s : State) : State := readBE16 s .x24 .x9 6#64 7#64

theorem version_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 220 versionOps = true := rfl

def versionExit (s : State) : State :=
  if s.readReg64 .x9 = 0#64 then s.setPC (s.pc + 380#64) else s.advancePC

def versionTrace (base sp clear : Addr) (zero : Bool) : List InstructionObservation :=
  readBE16Trace (base + 220#64) sp clear 6#64 7#64 ++
    [⟨base + 232#64, if zero then base + 612#64 else base + 236#64, sp, sp, []⟩]

theorem version_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 220#64) (code : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (a : s.mem.canRead (s.readReg64 .x24 + 6#64) 1 = true)
    (b : s.mem.canRead (s.readReg64 .x24 + 7#64) 1 = true) :
    ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events (versionExit (versionRead s)) ∧
      events.length = 4 ∧
      (versionExit (versionRead s)).pc =
        (if be16 s.mem (s.readReg64 .x24 + 6#64) (s.readReg64 .x24 + 7#64) = 0#64
         then base + 612#64 else base + 236#64) ∧
      events = versionTrace base s.sp (s.readReg64 .x24)
        (decide (be16 s.mem (s.readReg64 .x24 + 6#64) (s.readReg64 .x24 + 7#64) = 0#64)) := by
  let t := versionRead s
  have effect : runDecoded versionOps s = t := readBE16_x24_effect s .x9 6#64 7#64 a b
  have range : t.readReg64 .x9 = be16 s.mem (s.readReg64 .x24 + 6#64) (s.readReg64 .x24 + 7#64) := by
    simp [t, versionRead, readBE16, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have first := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) (version_checked calls) pc code
    (show (runDecoded versionOps s).status = .Running by rw [effect]; exact live)
  rw [effect] at first
  have tPC : t.pc = base + 232#64 := by
    change s.pc + 12#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have branch : decodeAt (fun addr => program addr calls) 232 = some (.cbz .W32 false .x9 380#64) := rfl
  have value (h l : BitVec 8) :
      ((((h.zeroExtend 64 <<< (8 : Nat)) ||| l.zeroExtend 64).truncate 32).zeroExtend 64 == 0#64) =
      (((h.zeroExtend 64 <<< (8 : Nat)) ||| l.zeroExtend 64) == 0#64) := by
    have preserved : (((h ++ l).setWidth 64).setWidth 32).setWidth 64 = (h ++ l).setWidth 64 := by
      rw [BitVec.setWidth_setWidth_of_le (k := 32) (l := 64) _ (by decide)]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth_of_le (show 32 ≤ 64 by decide),
        BitVec.toNat_setWidth_of_le (show 16 ≤ 32 by decide),
        BitVec.toNat_setWidth_of_le (show 16 ≤ 64 by decide)]
    rw [BitVec.setWidth_append_eq_shiftLeft_setWidth_or] at preserved
    change ((((h.setWidth 64 <<< (8 : Nat)) ||| l.setWidth 64).setWidth 32).setWidth 64 == 0#64) = _
    rw [preserved]
  have step : execute (.cbz .W32 false .x9 380#64) t = versionExit t := by
    change (if (t.readReg32 .x9).zeroExtend 64 == 0#64 then t.setPC (t.pc + 380#64) else t.advancePC) = _
    rw [show t.readReg32 .x9 = (t.readReg64 .x9).truncate 32 by rfl, range]
    simp only [be16, value, beq_iff_eq, versionExit, range]
  have second := one_step (copy := copy) (ctr := ctr) (loadBE := loadBE) tPC (by decide) branch
    (first.keeps_code code) (.localStep (by rfl)) (show t.status = .Running from live)
    (by rw [step]; unfold versionExit; split <;> exact live)
  rw [step] at second
  have finalPC : (versionExit t).pc =
      (if be16 s.mem (s.readReg64 .x24 + 6#64) (s.readReg64 .x24 + 7#64) = 0#64
       then base + 612#64 else base + 236#64) := by
    unfold versionExit
    rw [range]
    split <;> change t.pc + _ = _ <;> rw [tPC, BitVec.add_assoc] <;> rfl
  refine ⟨_, first.append second, rfl, finalPC, ?_⟩
  have versionSP : (versionExit t).sp = s.sp := by
    unfold versionExit
    split <;> rfl
  have tSP : t.sp = s.sp := rfl
  unfold versionTrace
  change decodedEvents (readBE16Ops .x24 .x9 6#64 7#64) s ++
    [⟨t.pc, (execute (.cbz .W32 false .x9 380#64) t).pc, t.sp,
      (execute (.cbz .W32 false .x9 380#64) t).sp, []⟩] = _
  rw [(readBE16_x24_effects s .x9 6#64 7#64 a b).2 (by decide), pc, tPC, tSP, step, finalPC, versionSP]
  simp

end Discv5.PacketDecode.ARM64
