import ImportedProofs.Discv5PacketDecode.ARM64.Static

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def flagStore : Instr := .str .X64 .x25 (.Offset .x21 32#64)

def flagNonceOps : List Instr :=
  [byte .x25 .x24 8#64, flagStore,
   .addSubImm .W64 .ADD .x0 .x21 16 false,
   .addSubImm .W64 .ADD .x1 .x24 9 false,
   .moveWide .W64 .MOVZ .x2 12 0]

def packetFlag (s : State) : Addr := (s.mem.read8 (s.readReg64 .x24 + 8#64)).zeroExtend 64

def nonceArgs (s : State) : State :=
  let r := (((s.writeReg64 .x25 (packetFlag s)).writeReg64 .x0 (s.readReg64 .x21 + 16#64))
    |>.writeReg64 .x1 (s.readReg64 .x24 + 9#64)).writeReg64 .x2 12#64
  (r.setMem (s.mem.write64 (s.readReg64 .x21 + 32#64) (packetFlag s))).setPC (s.pc + 20#64)

theorem flag_nonce_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 236 flagNonceOps = true := rfl

def flagNonceTrace (pc sp masked header : Addr) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, masked + 8#64, 1⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨true, header + 32#64, 8⟩]⟩,
   sequential (pc + 8#64) sp, sequential (pc + 12#64) sp, sequential (pc + 16#64) sp]

theorem flag_nonce_effect (s : State)
    (read : s.mem.canRead (s.readReg64 .x24 + 8#64) 1 = true)
    (write : s.mem.canWrite (s.readReg64 .x21 + 32#64) 8 = true) :
    runDecoded flagNonceOps s = nonceArgs s ∧
      decodedEvents flagNonceOps s = flagNonceTrace s.pc s.sp (s.readReg64 .x24) (s.readReg64 .x21) := by
  let t := (s.writeReg64 .x25 (packetFlag s)).advancePC
  have first : execute (byte .x25 .x24 8#64) s = t := byte_effect s .x25 .x24 8#64 (by decide) read
  have second : execute flagStore t =
      (t.setMem (s.mem.write64 (s.readReg64 .x21 + 32#64) (packetFlag s))).advancePC := by
    have guard : s.mem.canWrite (s.regs.regs 21#5 + 32#64) 8 = true := by
      exact write
    simp [flagStore, execute, execInstWithSvc, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned, evalAddrMode, guard, t, State.writeReg64, State.readReg64,
      RegFile.read, RegFile.write, State.advancePC, Memory.writeSized]
  constructor
  · simp only [flagNonceOps, runDecoded, show execInstWithSvc noSyscalls = execute from rfl, first, second]
    simp [execute, execInstWithSvc, execAddSubImm, evalAddSub, execMoveWide, nonceArgs, t,
      State.writeReg, State.writeReg64, State.readReg, State.readReg64, State.setMem, State.setPC, State.advancePC,
      RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc]
  · simp only [flagNonceOps, decodedEvents, instructionObservation,
      show execInstWithSvc noSyscalls = execute from rfl, first, second]
    simp [flagNonceTrace, sequential, dataAccesses, byte, flagStore, evalAddrMode, MemWidth.bytes,
      execute, execInstWithSvc, execAddSubImm, evalAddSub, execMoveWide, t,
      State.writeReg, State.writeReg64, State.readReg, State.readReg64, State.setMem,
      State.advancePC, RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc]

theorem flag_nonce_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 236#64) (code : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (read : s.mem.canRead (s.readReg64 .x24 + 8#64) 1 = true)
    (write : s.mem.canWrite (s.readReg64 .x21 + 32#64) 8 = true) :
    ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events (nonceArgs s) ∧
      events.length = 5 ∧ (nonceArgs s).pc = base + 256#64 ∧
      events = flagNonceTrace (base + 236#64) s.sp (s.readReg64 .x24) (s.readReg64 .x21) := by
  obtain ⟨effect, trace⟩ := flag_nonce_effect s read write
  have run := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) (flag_nonce_checked calls) pc code
    (show (runDecoded flagNonceOps s).status = .Running by rw [effect]; exact live)
  rw [effect] at run
  refine ⟨_, run, rfl, ?_, pc ▸ trace⟩
  change s.pc + 20#64 = _
  rw [pc, BitVec.add_assoc]
  rfl

theorem nonce_args (s : State) :
    let t := nonceArgs s
    t.readReg64 .x0 = s.readReg64 .x21 + 16#64 ∧ t.readReg64 .x1 = s.readReg64 .x24 + 9#64 ∧
    t.readReg64 .x2 = 12#64 ∧ t.readReg64 .x25 = packetFlag s ∧ t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.mem = s.mem.write64 (s.readReg64 .x21 + 32#64) (packetFlag s) ∧ t.sp = s.sp ∧ t.status = s.status := by
  simp [nonceArgs, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, State.setMem, State.setPC]

end Discv5.PacketDecode.ARM64
