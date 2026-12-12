import ImportedProofs.Discv5PacketDecode.ARM64.Native

import Proofs.Discv5NodeRemoveARM64Step

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Discv5.Model.NodeRemove.ARM64 (compare32 compare32_zero eval_compareByte)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def word (dest addr : Reg) (off : Addr) : Instr := .ldr .W32 .W32 false dest (.Offset addr off)
private def half (dest addr : Reg) (off : Addr) : Instr := .ldr .W32 .H16 false dest (.Offset addr off)
private def cmp : Instr := .addSubShift .W32 .SUBS .xzr .x9 .x10 .LSL 0

private def firstOps : List Instr :=
  [.addSubImm .W64 .ADD .x24 .sp 544 false, .moveWide .W64 .MOVZ .x0 6 0, .adr false .x16 1304#64,
    word .x9 .x24 0#64, word .x10 .x16 0#64, cmp]

private def lastOps : List Instr := [half .x9 .x24 4#64, half .x10 .x16 4#64, cmp]

def clearBase (s : State) : Addr := s.sp + 544#64

def protocolStart (s : State) : State :=
  (((s.writeReg64 .x24 (clearBase s)).writeReg64 .x0 6#64).writeReg64 .x16 (s.pc + 1312#64)).setPC
    (s.pc + 12#64)

private theorem protocol_setup (s : State) :
    runDecoded (firstOps.take 3) s = protocolStart s := by
  simp [firstOps, runDecoded, execInstWithSvc, evalAddSub, protocolStart, clearBase, State.advancePC,
    State.setPC, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    RegFile.write, addWithCarry64_add, BitVec.add_assoc]

private theorem first_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 176 firstOps = true := rfl

private theorem last_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 204 lastOps = true := rfl

def comparisonFailed (s : State) (offset : Addr) : State :=
  if s.pstate.z then s.advancePC else s.setPC (s.pc + offset)

theorem branch_ne {base copy ctr loadBE : Addr} {calls : CallWords} {offset : Nat}
    {delta : Addr} {s : State} (pc : s.pc = base + BitVec.ofNat 64 offset)
    (fit : offset < 2^64) (image : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (code : decodeAt (fun addr => program addr calls) offset = some (.bCond .NE delta)) :
    LinkedExecution (imageAt base copy ctr loadBE calls) s [instructionObservation (.bCond .NE delta) s]
      (comparisonFailed s delta) := by
  have effect : execute (.bCond .NE delta) s = comparisonFailed s delta := by
    change (if !s.pstate.z then s.setPC (s.pc + delta) else s.advancePC) = _
    simp only [comparisonFailed]
    cases s.pstate.z <;> rfl
  have ran := one_step (copy := copy) (ctr := ctr) (loadBE := loadBE) pc fit code image
    (.localStep (by rfl)) live (by rw [effect]; unfold comparisonFailed; split <;> exact live)
  rwa [effect] at ran

theorem first_branch_decoded (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 200 = some (.bCond .NE 412#64) := rfl

theorem last_branch_decoded (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 216 = some (.bCond .NE 396#64) := rfl

def compareProtocol (s : State) (width : MemWidth) (off : Addr) : State :=
  let a := s.mem.readSized width false (s.readReg64 .x24 + off)
  let b := s.mem.readSized width false (s.readReg64 .x16 + off)
  let t := (s.writeReg .W32 .x9 a).writeReg .W32 .x10 b
  (t.setPState (compare32 a b)).setPC (s.pc + 12#64)

def compareTrace (pc sp left right : Addr) (width : Nat) : List InstructionObservation :=
  [sequential pc sp [⟨false, left, width⟩],
   sequential (pc + 4#64) sp [⟨false, right, width⟩], sequential (pc + 8#64) sp]

private theorem compare_effects (s : State) (width : MemWidth) (off : Addr)
    (a : s.mem.canRead (s.readReg64 .x24 + off) width.bytes = true)
    (b : s.mem.canRead (s.readReg64 .x16 + off) width.bytes = true) :
    runDecoded [.ldr .W32 width false .x9 (.Offset .x24 off),
      .ldr .W32 width false .x10 (.Offset .x16 off), cmp] s = compareProtocol s width off ∧
      decodedEvents [.ldr .W32 width false .x9 (.Offset .x24 off),
        .ldr .W32 width false .x10 (.Offset .x16 off), cmp] s =
      compareTrace s.pc s.sp (s.readReg64 .x24 + off) (s.readReg64 .x16 + off) width.bytes := by
  let x := s.mem.readSized width false (s.readReg64 .x24 + off)
  let y := s.mem.readSized width false (s.readReg64 .x16 + off)
  let t := (s.writeReg .W32 .x9 x).advancePC
  let u := (t.writeReg .W32 .x10 y).advancePC
  have first : execute (.ldr .W32 width false .x9 (.Offset .x24 off)) s = t := by
    change (if !s.mem.canRead (s.readReg64 .x24 + off) width.bytes then _ else _) = _
    rw [a]
    rfl
  have address : t.readReg64 .x16 = s.readReg64 .x16 := by
    simp [t, State.advancePC, State.writeReg, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write]
  have second : execute (.ldr .W32 width false .x10 (.Offset .x16 off)) t = u := by
    change (if !s.mem.canRead (t.readReg64 .x16 + off) width.bytes then _ else _) = _
    rw [address, b]
    rfl
  have compared : execute cmp u = compareProtocol s width off := by
    rw [show execute cmp u = (u.setPState (compare32 (u.readReg64 .x9) (u.readReg64 .x10))).advancePC
      from eval_compareByte u 9 10]
    simp [u, t, x, y, compareProtocol, compare32, State.advancePC, State.setPC, State.setPState,
      State.writeReg, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
      BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  constructor
  · change execute cmp
      (execute (.ldr .W32 width false .x10 (.Offset .x16 off))
        (execute (.ldr .W32 width false .x9 (.Offset .x24 off)) s)) = _
    rw [first, second, compared]
  · simp only [decodedEvents, instructionObservation,
      show execInstWithSvc noSyscalls = execute from rfl, first, second, compared]
    simp [compareTrace, sequential, dataAccesses, cmp, evalAddrMode, compareProtocol, t, u,
      State.advancePC, State.writeReg, State.writeReg64, State.setPState, State.setPC, State.readReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc]

theorem compareProtocol_zero (s : State) (width : MemWidth) (off : Addr) :
    (compareProtocol s width off).pstate.z =
      decide ((s.mem.readSized width false (s.readReg64 .x24 + off)).truncate 32 =
        (s.mem.readSized width false (s.readReg64 .x16 + off)).truncate 32) :=
  compare32_zero _ _

def firstProtocolTrace (pc sp left right : Addr) : List InstructionObservation :=
  [sequential pc sp, sequential (pc + 4#64) sp, sequential (pc + 8#64) sp] ++
    compareTrace (pc + 12#64) sp left right 4

theorem protocol_first_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 176#64) (code : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (a : s.mem.canRead (clearBase s) 4 = true)
    (b : s.mem.canRead (base + protocolOffset) 4 = true) :
    let t := compareProtocol (protocolStart s) .W32 0#64
    LinkedExecution (imageAt base copy ctr loadBE calls) s (decodedEvents firstOps s) t ∧
      t.pc = base + 200#64 ∧ t.status = .Running ∧
      decodedEvents firstOps s = firstProtocolTrace s.pc s.sp (clearBase s) (base + protocolOffset) := by
  let u := protocolStart s
  have addr1 : u.readReg64 .x24 + 0#64 = clearBase s := by
    simp [u, protocolStart, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write]
  have addr2 : u.readReg64 .x16 + 0#64 = base + protocolOffset := by
    simp [u, protocolStart, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write,
      pc, protocolOffset, BitVec.add_assoc]
  have effect : runDecoded firstOps s = compareProtocol u .W32 0#64 := by
    change runDecoded [word .x9 .x24 0#64, word .x10 .x16 0#64, cmp]
      (runDecoded (firstOps.take 3) s) = _
    rw [protocol_setup]
    exact (compare_effects u .W32 0#64 (addr1 ▸ a) (addr2 ▸ b)).1
  have ran := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) (first_checked calls) pc code
    (show (runDecoded firstOps s).status = .Running by rw [effect]; exact live)
  rw [effect] at ran
  refine ⟨ran, ?_, live, ?_⟩
  · change s.pc + 12#64 + 12#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · change decodedEvents ((firstOps.take 3) ++ [word .x9 .x24 0#64, word .x10 .x16 0#64, cmp]) s = _
    rw [Crypto.HMACSHA256.ARM64.decodedEvents_append, protocol_setup]
    simp only [word]
    rw [(compare_effects u .W32 0#64 (addr1 ▸ a) (addr2 ▸ b)).2, addr1, addr2]
    simp [firstOps, firstProtocolTrace, word, cmp, decodedEvents, instructionObservation, dataAccesses,
      sequential, execInstWithSvc, evalAddSub, protocolStart, u, State.advancePC, State.setPC, State.readReg,
      State.readReg64, State.writeReg, State.writeReg64, RegFile.write, addWithCarry64_add, BitVec.add_assoc]

theorem protocol_last_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 204#64) (code : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (a : s.mem.canRead (s.readReg64 .x24 + 4#64) 2 = true)
    (b : s.mem.canRead (s.readReg64 .x16 + 4#64) 2 = true) :
    let t := compareProtocol s .H16 4#64
    LinkedExecution (imageAt base copy ctr loadBE calls) s (decodedEvents lastOps s) t ∧
      t.pc = base + 216#64 ∧ t.status = .Running ∧
      decodedEvents lastOps s = compareTrace s.pc s.sp (s.readReg64 .x24 + 4#64)
        (s.readReg64 .x16 + 4#64) 2 := by
  have effect : runDecoded lastOps s = compareProtocol s .H16 4#64 :=
    (compare_effects s .H16 4#64 a b).1
  have ran := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) (last_checked calls) pc code
    (show (runDecoded lastOps s).status = .Running by rw [effect]; exact live)
  rw [effect] at ran
  refine ⟨ran, ?_, live, (compare_effects s .H16 4#64 a b).2⟩
  change s.pc + 12#64 = _
  rw [pc, BitVec.add_assoc]
  rfl

end Discv5.PacketDecode.ARM64
