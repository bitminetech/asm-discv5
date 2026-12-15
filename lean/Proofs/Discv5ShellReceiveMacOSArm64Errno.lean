import Proofs.Discv5ShellReceiveMacOSArm64Delivery

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (observe)
open Discv5.ShellReceive.MacOS.Imports (Image armImages)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

theorem read_errno_write (m : Memory) (a : Address) (v : BitVec 32) :
    (m.write32 a v).read32 a = v := by
  simp [Memory.read32, Memory.write32, Memory.read8, Memory.write8, BitVec.add_right_inj]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

theorem failed_receive_errno {req : Discv5.ShellReceive.ReceiveRequest}
    (process : ProcessView) (s : State) (reply : NativeReceive req)
    (errno : UInt32) {writes} (failed : reply.reply = .failed errno writes) :
    (receiveReturn process s reply).memory.read32 process.errnoAddress = errno.toBitVec := by
  simp only [receiveReturn, failed, ordinaryReturn, Option.elim_some]
  exact read_errno_write _ _ _

def errnoImport : Image (BitVec 32) := armImages[19]

private theorem errnoImport_mem : errnoImport ∈ armImages :=
  List.getElem_mem (by decide : 19 < armImages.length)

theorem errnoImport_site : errnoImport.callOffset = 836 ∧ errnoImport.symbol = "___error" ∧
    tailImport errnoImport = false := by decide +kernel

def beforeErrnoStub (base : Address) (s : State) : State :=
  (linkedProgram base).evalInst (invocationInstruction errnoImport) s

def atErrno (base : Address) (exports : String → Address) (s : State) : State :=
  atPlatform errnoImport exports (beforeErrnoStub base s)

def resumedErrno (base : Address) (exports : String → Address) (s : State)
    (abi : ABICompletion) (process : ProcessView) : State :=
  nativeReturn {abi with value := process.errnoAddress} (atErrno base exports s) s.mem

set_option maxRecDepth 5000 in
theorem errno_native_segment {base stop : Address} {exports : String → Address} {s : State}
    (image : Loaded Linked.words base s.mem)
    (mapped : ResolvedImports (base - Linked.base) exports s.mem)
    (slideAligned : (base - Linked.base) &&& 0xfff#64 = 0) (pc : s.pc = base + 836)
    (running : s.status = .Running) (away : s.pc ≠ stop)
    (abi : ABICompletion) (process : ProcessView) :
    let returned := resumedErrno base exports s abi process
    ∃ trace,
      Segment base stop s [observe (invocationInstruction errnoImport) s] (beforeErrnoStub base s) ∧
      ImportedExec base (base - Linked.base) errnoImport (beforeErrnoStub base s) trace
        (atErrno base exports s) ∧ trace.length = 3 ∧ (atErrno base exports s).pc = exports "___error" ∧
      returned.pc = sitePC base 210 ∧ returned.sp = s.sp ∧ returned.status = .Running ∧
      returned.readReg64 .x0 = process.errnoAddress ∧ returned.mem = s.mem := by
  obtain ⟨trace, service, _, symbol, caller, imported, count, target, continued,
    stack, live, value, memory⟩ := invocation_resume errnoImport_mem image mapped slideAligned
      (show s.pc = base + BitVec.ofNat 64 errnoImport.callOffset from pc)
      running away {abi with value := process.errnoAddress} s.mem
  have reached : (atErrno base exports s).pc = exports "___error" := by
    rw [atErrno, beforeErrnoStub, target, symbol, errnoImport_site.2.1]
  have returned : (resumedErrno base exports s abi process).pc = sitePC base 210 := by
    rw [resumedErrno, atErrno, beforeErrnoStub, continued, pc, errnoImport_site.2.2]
    simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨trace, caller, imported, count, reached, returned, stack, live, value, memory⟩

def loadErrno : Instr := .ldr .W32 .W32 false .x0 (.Offset .x0 0)

def moveErrno : Instr := .logicalShift .W32 .ORR (.gpr 9) .xzr .x0 .LSL 0

def readErrno (s : State) : State :=
  (s.writeReg32 .x0 (s.mem.read32 (s.readReg64 .x0))).advancePC

def errorOutput (s : State) : State :=
  ((readErrno s).writeReg32 (.gpr 9) (s.mem.read32 (s.readReg64 .x0))).advancePC

theorem load_errno_execution (base : Address) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true) :
    (linkedProgram base).evalInst loadErrno s = readErrno s := by
  simp [loadErrno, readErrno, Program.evalInst, execInstWithSvc, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, readable, Memory.readSized,
    State.writeReg, State.writeReg32]

theorem move_errno_execution (base : Address) (s : State) :
    (linkedProgram base).evalInst moveErrno (readErrno s) = errorOutput s := by
  simp [moveErrno, Program.evalInst, execInstWithSvc, readErrno, errorOutput, State.readReg,
    evalLogical, shiftVal, shift32, State.readReg32, State.writeReg, State.readReg64,
    State.writeReg32, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]

set_option maxRecDepth 4096 in
theorem errno_output_segment {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base 210) (away : s.pc ≠ stop) (nextAway : sitePC base 211 ≠ stop)
    (readable : s.mem.canRead (s.readReg64 .x0) 4 = true) :
    ∃ trace, trace.length = 2 ∧ Segment base stop s trace (errorOutput s) ∧
      (errorOutput s).pc = sitePC base 212 ∧
      (errorOutput s).readReg64 (.gpr 9) = (s.mem.read32 (s.readReg64 .x0)).zeroExtend 64 := by
  let i : Slot := ⟨210, by rw [Linked.length]; decide⟩
  let j : Slot := ⟨211, by rw [Linked.length]; decide⟩
  have first := linked_step image running away i pc (by decide +kernel :
    decode Linked.words[i.val] = some loadErrno)
  have mid : (readErrno s).pc = sitePC base 211 := by
    change s.pc + 4 = _
    rw [pc]
    simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  have second := linked_step (s := readErrno s) image running (mid ▸ nextAway) j mid
    (by decide +kernel : decode Linked.words[j.val] = some moveErrno)
  rw [load_errno_execution base s readable] at first
  rw [move_errno_execution] at second
  refine ⟨_, rfl, first.append second, ?_, rfl⟩
  change s.pc + 4#64 + 4#64 = _
  rw [pc]
  simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]

end Discv5.ShellReceive.MacOS.ARM64
