import Proofs.Discv5ShellReceiveMacOSArm64Segment
import Proofs.Discv5ShellReceiveMacOSArm64ServiceReplies
import Proofs.Discv5IPLANARM64Run

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline

def loadSocket : Instr := .ldr .W32 .H16 false (.gpr 22) (.Offset .sp 206)
def checkSocket : Instr := .cbz .W32 true (.gpr 22) 216
def loadQueue : Instr := .ldr .W32 .H16 false (.gpr 9) (.Offset .sp 214)
def compareQueue : Instr := .addSubImm .W32 .SUBS .xzr (.gpr 9) 1 false
def checkQueue : Instr := .bCond .EQ 204

theorem poll_dispatch_image : ((Linked.words.drop 92).take 5).map decode =
    [loadSocket, checkSocket, loadQueue, compareQueue, checkQueue].map some := by decide +kernel

def dispatch (base : Address) (s : State) : State :=
  let p := linkedProgram base
  let socket := p.evalInst loadSocket s
  let branch := p.evalInst checkSocket socket
  if s.mem.read16 (s.sp + 206) ≠ 0 then branch
  else p.evalInst checkQueue (p.evalInst compareQueue (p.evalInst loadQueue branch))

private theorem load_halfword (base : Address) (s : State) (off : Address) (dst : Reg)
    (aligned : s.spAligned = true) (readable : s.mem.canRead (s.sp + off) 2 = true) :
    (linkedProgram base).evalInst (.ldr .W32 .H16 false dst (.Offset .sp off)) s =
      (s.writeReg .W32 dst ((s.mem.read16 (s.sp + off)).zeroExtend 64)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + off) 2) then _ else _) = _
  rw [readable]
  rfl

theorem dispatch_target (base : Address) (s : State)
    (aligned : s.spAligned = true)
    (socketGrant : s.mem.canRead (s.sp + 206) 2 = true)
    (queueGrant : s.mem.canRead (s.sp + 214) 2 = true) :
    (dispatch base s).pc =
      if s.mem.read16 (s.sp + 206) ≠ 0 ∨ s.mem.read16 (s.sp + 214) = 1
      then s.pc + 220 else s.pc + 20 := by
  unfold dispatch loadSocket loadQueue
  dsimp only
  rw [load_halfword base s 206 _ aligned socketGrant]
  let socket := s.mem.read16 (s.sp + 206)
  let queue := s.mem.read16 (s.sp + 214)
  let readSocket := (s.writeReg .W32 (.gpr 22) (socket.zeroExtend 64)).advancePC
  have socketReg : readSocket.readReg .W32 (.gpr 22) = socket.zeroExtend 64 := by
    simp [readSocket, State.readReg, State.readReg32, State.writeReg, State.writeReg64,
      State.readReg64, State.advancePC, RegFile.write, RegFile.read, BitVec.truncate,
      BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have socketTest : (linkedProgram base).evalInst checkSocket readSocket =
      readSocket.setPC (if socket = 0 then s.pc + 8 else s.pc + 220) := by
    change (if (readSocket.readReg .W32 (.gpr 22) == 0#64) != true then _ else _) = _
    rw [socketReg]
    have widen : socket.zeroExtend 64 = 0#64 ↔ socket = 0#16 := by
      constructor
      · intro same
        have reduced := congrArg (BitVec.truncate 16) same
        simpa [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le] using reduced
      · intro equality
        rw [equality]
        decide
    simp only [bne_iff_ne]
    by_cases empty : socket = 0
    · have cut : ¬((socket.zeroExtend 64 == 0#64) ≠ true) := by simp [widen.mpr empty]
      rw [if_neg cut, if_pos empty]
      change readSocket.setPC (s.pc + 4#64 + 4#64) = _
      rw [BitVec.add_assoc]
      rfl
    · have cut : (socket.zeroExtend 64 == 0#64) ≠ true := by
        intro equal
        exact empty (widen.mp (beq_iff_eq.mp equal))
      rw [if_pos cut, if_neg empty]
      change readSocket.setPC (s.pc + 4#64 + 216#64) = _
      rw [BitVec.add_assoc]
      rfl
  change (if socket ≠ 0 then (linkedProgram base).evalInst checkSocket readSocket else _).pc = _
  rw [socketTest]
  by_cases ready : socket ≠ 0
  · rw [if_pos ready, if_neg ready, if_pos (Or.inl (show s.mem.read16 (s.sp + 206) ≠ 0 from ready))]
    rfl
  · have empty : socket = 0 := Classical.not_not.mp ready
    simp only [if_neg ready, if_pos empty]
    let next := readSocket.setPC (s.pc + 8)
    have nextGrant : next.mem.canRead (next.sp + 214) 2 = true := queueGrant
    rw [load_halfword base next 214 _ aligned nextGrant]
    let readQueue := (next.writeReg .W32 (.gpr 9) (queue.zeroExtend 64)).advancePC
    have queueReg : readQueue.readReg32 (.gpr 9) = queue.zeroExtend 32 := by
      simp [readQueue, State.readReg32, State.writeReg, State.writeReg64,
        State.readReg64, State.advancePC, RegFile.write, RegFile.read, BitVec.truncate,
        BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
    have compare :
        ((linkedProgram base).evalInst compareQueue readQueue).pstate.z =
          (queue.zeroExtend 32 == 1#32) := by
      have effect : (linkedProgram base).evalInst compareQueue readQueue =
          Discv5.IPLAN.ARM64.compared32 readQueue (.gpr 9) 1 :=
        Discv5.IPLAN.ARM64.cmp32_effect base readQueue (.gpr 9) 1
      rw [effect]
      change (AddWithCarry32 (readQueue.readReg32 (.gpr 9)) (~~~(1#32)) true).2.z = _
      rw [queueReg]
      exact Discv5.IPLAN.ARM64.cmp32_eq _ _
    have condition :
        ConditionHolds .EQ ((linkedProgram base).evalInst compareQueue readQueue).pstate =
          (queue.zeroExtend 32 == 1#32) := compare
    have comparePC : ((linkedProgram base).evalInst compareQueue readQueue).pc = s.pc + 16 := by
      change s.pc + 8 + 4 + 4 = _
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rfl
    change ((linkedProgram base).evalInst checkQueue ((linkedProgram base).evalInst compareQueue readQueue)).pc = _
    unfold checkQueue
    let tested := (linkedProgram base).evalInst compareQueue readQueue
    change (if ConditionHolds .EQ tested.pstate then
      tested.setPC (tested.pc + 204) else tested.advancePC).pc = _
    change ConditionHolds .EQ tested.pstate = _ at condition
    change tested.pc = _ at comparePC
    rw [condition]
    have decision : queue.zeroExtend 32 = 1#32 ↔ queue = 1#16 := by
      constructor
      · intro eqOne
        have reduced := congrArg (BitVec.truncate 16) eqOne
        simpa [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le] using reduced
      · intro equality
        rw [equality]
        decide
    by_cases elapsed : queue = 1#16
    · rw [if_pos (beq_iff_eq.mpr (decision.mpr elapsed))]
      rw [if_pos (Or.inr (show s.mem.read16 (s.sp + 214) = 1 from elapsed))]
      change tested.pc + 204 = _
      rw [comparePC, BitVec.add_assoc]
      rfl
    · rw [if_neg (fun equal => elapsed (decision.mp (beq_iff_eq.mp equal)))]
      rw [if_neg (fun evidence => evidence.elim (fun nonzero => nonzero empty) elapsed)]
      change tested.pc + 4 = _
      rw [comparePC, BitVec.add_assoc]
      rfl

private theorem byte_write (m : Memory) (a b : Address) (value : BitVec 8) :
    (m.write8 a value).read8 b = if b = a then value else m.read8 b := by
  by_cases same : b = a <;> simp [Memory.read8, Memory.write8, same]

set_option maxHeartbeats 1000000 in
private theorem two_poll_words (memory : Memory) (base : Address) (socket queue : BitVec 16) :
    let m := (memory.write16 (base + 6) socket).write16 (base + 14) queue
    m.read16 (base + 6) = socket ∧ m.read16 (base + 14) = queue := by
  simp only [Memory.read16, Memory.write16, byte_write, BitVec.add_zero, BitVec.add_assoc,
    BitVec.reduceAdd]
  simp only [BitVec.add_right_inj, BitVec.reduceEq, if_false, if_true]
  have combine (word : BitVec 16) : word.extractLsb' 8 8 ++ word.extractLsb' 0 8 = word := by
    rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8)]
    exact BitVec.extractLsb'_eq_self
  simp only [combine, and_self]

theorem poll_words_flow (base : Address) (s : State) (socket queue : BitVec 16)
    (memory : Memory)
    (copyout : let m := (memory.write16 (s.sp + 200 + 6) socket).write16 (s.sp + 200 + 14) queue
      m = s.mem)
    (aligned : s.spAligned = true)
    (socketGrant : s.mem.canRead (s.sp + 206) 2 = true)
    (queueGrant : s.mem.canRead (s.sp + 214) 2 = true) :
    (dispatch base s).pc = if socket ≠ 0 ∨ queue = 1 then s.pc + 220 else s.pc + 20 := by
  obtain ⟨socketWord, queueWord⟩ := two_poll_words memory (s.sp + 200) socket queue
  rw [copyout] at socketWord queueWord
  rw [BitVec.add_assoc] at socketWord queueWord
  change s.mem.read16 (s.sp + 206) = socket at socketWord
  change s.mem.read16 (s.sp + 214) = queue at queueWord
  rw [dispatch_target base s aligned socketGrant queueGrant, socketWord, queueWord]

theorem resumed_pair_route (base : Address) (s : State)
    (process : Discv5.ShellReceive.MacOS.X86_64.ProcessView)
    (abi : ABICompletion) (native : Discv5.ShellReceive.MacOS.X86_64.PairPollResult due origin)
    (returned : ServiceReturn) (socket queue : BitVec 16)
    (words : native.words = some (socket, queue))
    (response : pairPollReturn process s.mem (s.sp + 200) native = some returned)
    (aligned : (resume s abi returned).spAligned = true)
    (socketGrant : returned.memory.canRead (s.sp + 206) 2 = true)
    (queueGrant : returned.memory.canRead (s.sp + 214) 2 = true) :
    (dispatch base (resume s abi returned)).pc =
      if socket ≠ 0 ∨ queue = 1 then s.readReg64 .lr + 220 else s.readReg64 .lr + 20 := by
  have copyout : (s.mem.write16 (s.sp + 200 + 6) socket).write16
      (s.sp + 200 + 14) queue = returned.memory := by
    cases native <;> simp [Discv5.ShellReceive.MacOS.X86_64.PairPollResult.words] at words
    all_goals
      obtain ⟨rfl, rfl⟩ := words
      cases response
      rfl
  exact poll_words_flow base (resume s abi returned) socket queue s.mem
    copyout aligned socketGrant queueGrant

end Discv5.ShellReceive.MacOS.ARM64
