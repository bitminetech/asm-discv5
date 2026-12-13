import ImportedProofs.Secp256k1PublicKey.ARM64.Publish

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length frameMem savedRegister writeWords_word)
open Crypto.Poly1305.ARM64 (checkStraightLine run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs)
open Crypto.P256.PointLoad.ARM64 (compareModulus limbs)
open Crypto.Kzg.FrFromDigest (digestWords)

theorem open_code : checkStraightLine program 0 openFrame = true := by decide +kernel
theorem reads_code : checkStraightLine program 0x28 (readScalar ++ readOrder) = true := by decide +kernel

structure DispatchMemory (base : BitVec 64) (s : State) : Prop where
  stackAligned : s.spAligned = true
  savesAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  localAligned : (s.sp - 384#64) &&& 15#64 = 0#64
  saveWrites : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  saveReads : ∀ i : Fin 12,
    (frameMem s 96).canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  scalarRead : ReadBlock (frameMem s 96) (s.readReg64 .x0)
  tableRead : ReadBlock (frameMem s 96) (base + BitVec.ofNat 64 orderOffset)
  order : readLimbs (frameMem s 96) (base + BitVec.ofNat 64 orderOffset) = orderLimbs
  scalarKept : digestWords (frameMem s 96) (s.readReg64 .x0) = digestWords s.mem (s.readReg64 .x0)
  codeKept : (program base).CodeLoaded (frameMem s 96)

structure Dispatched (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + (if validScalar (digestWords s.mem (s.readReg64 .x0)).value then 0x74#64 else 0x128#64)
  stack : t.sp = s.sp - 384#64
  live : t.status = .Running
  memory : t.mem = frameMem s 96
  code : t.readReg64 .x0 = 4#64
  scalar : limbs t = digestWords s.mem (s.readReg64 .x0)
  output : t.readReg64 .x20 = s.readReg64 .x1

def dispatchInput (s : State) : State := runDecoded (readScalar ++ readOrder) (runDecoded openFrame s)
def dispatchEvents (s : State) : List InstructionObservation :=
  (decodedEvents openFrame s ++ decodedEvents (readScalar ++ readOrder) (runDecoded openFrame s)) ++
    validationEvents (dispatchInput s)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
theorem dispatch_replay_trace {base : BitVec 64} (s : State) (entry : DispatchMemory base s)
    (start : s.pc = base) (active : s.status = .Running)
    (image : (program base).CodeLoaded s.mem) :
    ∃ t, LinkedExecution (images base) s (dispatchEvents s) t ∧
      (dispatchEvents s).length = 29 ∧ Dispatched base s t ∧ t = checkedScalar (dispatchInput s) := by
  let f := runDecoded openFrame s
  let input := runDecoded (readScalar ++ readOrder) f
  let decision := checkedScalar input
  have frame := open_frame s entry.stackAligned entry.savesAligned entry.saveWrites
  have startRead : f.pc = base + 0x28#64 := by rw [show f.pc = _ from frame.pc, start]
  have table : f.pc + 0x1b88#64 = base + BitVec.ofNat 64 orderOffset := by
    rw [startRead]
    simp [orderOffset, BitVec.add_assoc]
  have openedMemory : f.mem = frameMem s 96 := frame.mem
  have reads := read_front f
    (by rw [openedMemory, show f.readReg64 .x19 = _ from frame.scalar]; exact entry.scalarRead)
    (by rw [openedMemory, table]; exact entry.tableRead)
  have inputPC : input.pc = base + 0x50#64 := by rw [show input.pc = _ from reads.pc, startRead]; simp [BitVec.add_assoc]
  have inputOrder : Crypto.P256.PointLoad.ARM64.modulusLimbs input = orderLimbs := by
    rw [reads.order, openedMemory, table, entry.order]
  have inputValue : limbs input = digestWords s.mem (s.readReg64 .x0) := by
    rw [reads.scalar, openedMemory, show f.readReg64 .x19 = _ from frame.scalar, entry.scalarKept]
  have inputLive : input.status = .Running := reads.live.trans (frame.live.trans active)
  have inputMem : input.mem = frameMem s 96 := reads.mem.trans frame.mem
  have effect := validation_effect input inputOrder
  have registers := validation_registers input
  have decisionPC : decision.pc = base + (if validScalar (digestWords s.mem (s.readReg64 .x0)).value then 0x74#64 else 0x128#64) := by
    rw [show decision.pc = _ from effect.1, inputValue, inputPC]
    split <;> simp [BitVec.add_assoc]
  have decisionStack : decision.sp = s.sp - 384#64 := effect.2.2.1.trans (reads.sp.trans frame.stack)
  have decisionLive : decision.status = .Running := effect.2.2.2.trans inputLive
  have decisionMem : decision.mem = frameMem s 96 := effect.2.1.trans inputMem
  have decisionCode : decision.readReg64 .x0 = 4#64 := registers.1.trans reads.failure
  have reopen := wrapper_fragment open_code (by simpa using start) image (frame.live.trans active)
  have rkey := wrapper_fragment reads_code startRead
    (by rw [openedMemory]; exact entry.codeKept) inputLive
  have rtest := validation_replay inputPC (by rw [inputMem]; exact entry.codeKept) inputLive
  refine ⟨decision, (reopen.append rkey).append rtest, ?_, ?_, rfl⟩
  · simp only [List.length_append, dispatchEvents, validationEvents, decodedEvents_length, List.length_cons, List.length_nil]
    decide +kernel
  exact ⟨decisionPC, decisionStack, decisionLive, decisionMem, decisionCode,
    registers.2.2.2.1.trans inputValue, registers.2.2.1.trans (reads.output.trans frame.destination)⟩

theorem dispatch_replay {base : BitVec 64} (s : State) (entry : DispatchMemory base s)
    (start : s.pc = base) (active : s.status = .Running)
    (image : (program base).CodeLoaded s.mem) :
    ∃ events t, LinkedExecution (images base) s events t ∧ events.length = 29 ∧ Dispatched base s t := by
  obtain ⟨out, run, length, result, _⟩ := dispatch_replay_trace s entry start active image
  exact ⟨dispatchEvents s, out, run, length, result⟩

end Discv5.Imported.Secp256k1PublicKey.ARM64
