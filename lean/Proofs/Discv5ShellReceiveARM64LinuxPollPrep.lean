import Proofs.Discv5ShellReceiveARM64LinuxTimeout

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def pollDescriptor (socket : Socket) (t : State) : State :=
  (t.writeReg64 (.gpr 9) socket.descriptor.toBitVec).advancePC

def storeLocal32 (t : State) (off : Address) (src : BitVec 5) : State :=
  (t.setMem (t.mem.write32 (t.sp + off) (t.readReg32 (.gpr src)))).advancePC

theorem local_store32 {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (stack : t.sp = localBase s)
    {i : Slot} (position : t.pc = pcAt s.pc i) (off : Nat) (fits : off + 4 ≤ 224) (src : BitVec 5)
    (encoding : decoded i = some (.str .W32 (.gpr src) (.Offset .sp (BitVec.ofNat 64 off)))) :
    Replay s t
      [observe i (.str .W32 (.gpr src) (.Offset .sp (BitVec.ofNat 64 off))) t] []
      (storeLocal32 t (BitVec.ofNat 64 off) src) ∧
    Frame s (storeLocal32 t (BitVec.ofNat 64 off) src) := by
  let address := t.sp + BitVec.ofNat 64 off
  have aligned : t.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    rw [stack]
    exact local_aligned e
  have granted : t.mem.canWrite address 4 = true := by
    unfold address
    rw [stack]
    exact local_writable e stable fits
  have effect :
      (userProgram s.pc).evalInst (.str .W32 (.gpr src) (.Offset .sp (BitVec.ofNat 64 off))) t =
      storeLocal32 t (BitVec.ofNat 64 off) src := by
    change (if !t.spAligned then _ else _) = _
    rw [aligned]
    change (if !(t.mem.canWrite address 4) then _ else _) = _
    rw [granted]
    rfl
  have written := frame_write32 stable address (t.readReg32 (.gpr src)) (by
    intro j fit
    refine ⟨frame s, by simp [writableRegions], ?_⟩
    unfold address
    rw [stack]
    exact local_span e fits j fit)
  have after : Frame s (storeLocal32 t (BitVec.ofNat 64 off) src) :=
    frame_same_memory (by dsimp only [storeLocal32, address, State.advancePC, State.setMem]) written
  exact ⟨retire e stable position running encoding (by intro impossible; cases impossible) effect (by
    change WriteLoan s t (t.sp + BitVec.ofNat 64 off) 4
    rw [stack]
    exact local_write_loan e stable fits), after⟩

theorem descriptor_load {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running)
    (contextAddress : t.readReg64 (.gpr 19) = (context s).base)
    {i : Slot} (position : t.pc = pcAt s.pc i) (dst : BitVec 5)
    (instruction : decoded i = some (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr 19) 0))) :
    ∃ trace, Replay s t trace []
      ((t.writeReg64 (.gpr dst) socket.descriptor.toBitVec).advancePC) ∧
      trace.length = 1 := by
  have grant : t.mem.canRead (t.readReg64 (.gpr 19) + 0#64) 8 = true := by
    rw [contextAddress, BitVec.add_zero]
    have readable := read_permission stable (e.reads (context s) (by simp [readableRegions]))
      (off := 0) (width := 8) (by change 8 ≤ 64; decide)
    change t.mem.canRead ((context s).base + 0#64) 8 = true at readable
    rwa [BitVec.add_zero] at readable
  have descriptor : t.mem.read64 (context s).base = socket.descriptor.toBitVec := by
    rw [← e.storedSocket]
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro j fit
    apply frame_immutable e stable (r := context s) (by simp)
    exact Discv5.Bucket.ARM64.offset_in (e.regions (context s) (by simp [readableRegions]))
      (by change j < 64; omega)
  have executed := Discv5.Action.ARM64.load_gpr s.pc t dst 19 0 grant
  change (userProgram s.pc).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr 19) 0)) t =
    (t.writeReg64 (.gpr dst) (t.mem.read64 (t.readReg64 (.gpr 19) + 0#64))).advancePC at executed
  rw [contextAddress, BitVec.add_zero, descriptor] at executed
  exact ⟨_, retire e stable position running instruction (by intro impossible; cases impossible) executed (by
    change ReadLoan s t (t.readReg64 (.gpr 19) + 0#64) 8
    rw [contextAddress]
    exact read_loan e stable (r := context s) (by simp [readableRegions]) (by change 8 ≤ 64; decide)), rfl⟩


def pollFd (socket : Socket) (t : State) : State :=
  storeLocal32 (pollDescriptor socket t) 200 9

def pollIn (socket : Socket) (t : State) : State :=
  ((pollFd socket t).writeReg32 (.gpr 9) 1).advancePC

def pollRecord (socket : Socket) (t : State) : State :=
  storeLocal32 (pollIn socket t) 204 9

def pollPointer (socket : Socket) (t : State) : State :=
  ((pollRecord socket t).writeReg64 .x0 (t.sp + 200)).advancePC

def pollOne (socket : Socket) (t : State) : State :=
  ((pollPointer socket t).writeReg64 .x1 1).advancePC

def pollNoMask (socket : Socket) (t : State) : State :=
  ((pollOne socket t).writeReg64 (.gpr 3) 0).advancePC

def pollSigsetSize (socket : Socket) (t : State) : State :=
  ((pollNoMask socket t).writeReg64 (.gpr 4) 8).advancePC

def readyPoll (socket : Socket) (t : State) : State :=
  ((pollSigsetSize socket t).writeReg64 (.gpr 8) 73).advancePC

private theorem setup_poll_record {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (stack : t.sp = localBase s)
    (contextAddress : t.readReg64 (.gpr 19) = (context s).base)
    (position : t.pc = pcAt s.pc 21) :
    ∃ trace, Replay s t trace [] (pollRecord socket t) ∧
      trace.length = 4 ∧ Frame s (pollRecord socket t) := by
  obtain ⟨trace, load, len⟩ := descriptor_load e stable running contextAddress position 9 (by decide +kernel)
  have p22 : (pollDescriptor socket t).pc = pcAt s.pc 22 := by
    change t.pc + 4#64 = _
    rw [position]
    exact pc_step (by decide)
  obtain ⟨fd, fdFrame⟩ := local_store32 e (t := pollDescriptor socket t) stable running stack p22
    200 (by decide) 9 (by decide +kernel)
  have p23 : (pollFd socket t).pc = pcAt s.pc 23 := by
    change (pollDescriptor socket t).pc + 4#64 = _
    rw [p22]
    exact pc_step (by decide)
  have one : (userProgram s.pc).evalInst (.moveWide .W32 .MOVZ (.gpr 9) 1 0) (pollFd socket t) =
      pollIn socket t := rfl
  have move := retire e (u := pollFd socket t) fdFrame p23 running (by decide +kernel) (by decide) one
  have p24 : (pollIn socket t).pc = pcAt s.pc 24 := by
    change (pollFd socket t).pc + 4#64 = _
    rw [p23]
    exact pc_step (by decide)
  obtain ⟨record, recordFrame⟩ := local_store32 e (t := pollIn socket t) fdFrame running stack p24
    204 (by decide) 9 (by decide +kernel)
  refine ⟨_, (load.append fd).append (move.append record), ?_, recordFrame⟩
  simp only [List.length_append, List.length_cons, List.length_nil, len]

theorem setup_poll {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (stack : t.sp = localBase s)
    (contextAddress : t.readReg64 (.gpr 19) = (context s).base)
    (position : t.pc = pcAt s.pc 21) :
    ∃ trace, Replay s t trace [] (readyPoll socket t) ∧
      trace.length = 9 ∧ Frame s (readyPoll socket t) ∧ (readyPoll socket t).pc = pcAt s.pc pollSlot := by
  obtain ⟨trace, record, len, frame⟩ := setup_poll_record e stable running stack contextAddress position
  have p25 : (pollRecord socket t).pc = pcAt s.pc 25 := by
    change t.pc + 4#64 + 4#64 + 4#64 + 4#64 = _
    rw [position]
    simp only [pcAt, BitVec.add_assoc]
    rfl
  have p26 : (pollPointer socket t).pc = pcAt s.pc 26 := by
    change (pollRecord socket t).pc + 4#64 = _
    rw [p25]
    exact pc_step (by decide)
  have p27 : (pollOne socket t).pc = pcAt s.pc 27 := by
    change (pollPointer socket t).pc + 4#64 = _
    rw [p26]
    exact pc_step (by decide)
  have p28 : (pollNoMask socket t).pc = pcAt s.pc 28 := by
    change (pollOne socket t).pc + 4#64 = _
    rw [p27]
    exact pc_step (by decide)
  have p29 : (pollSigsetSize socket t).pc = pcAt s.pc 29 := by
    change (pollNoMask socket t).pc + 4#64 = _
    rw [p28]
    exact pc_step (by decide)
  have p30 : (readyPoll socket t).pc = pcAt s.pc pollSlot := by
    change (pollSigsetSize socket t).pc + 4#64 = _
    rw [p29]
    exact pc_step (by decide)
  have pointer : (userProgram s.pc).evalInst (.addSubImm .W64 .ADD .x0 .sp 200 false) (pollRecord socket t) =
      pollPointer socket t :=
    Discv5.Bucket.ARM64.add_imm s.pc (pollRecord socket t) .x0 .sp 200
  have r25 := retire e (u := pollRecord socket t) frame p25 running (by decide +kernel) (by decide) pointer
  have r26 := retire e (u := pollPointer socket t) frame p26 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ .x1 1 0) (pollPointer socket t) = pollOne socket t from rfl)
  have r27 := retire e (u := pollOne socket t) frame p27 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 3) 0 0) (pollOne socket t) = pollNoMask socket t from rfl)
  have r28 := retire e (u := pollNoMask socket t) frame p28 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 4) 8 0) (pollNoMask socket t) = pollSigsetSize socket t from rfl)
  have r29 := retire e (u := pollSigsetSize socket t) frame p29 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 8) 73 0) (pollSigsetSize socket t) = readyPoll socket t from rfl)
  refine ⟨_, record.append ((((r25.append r26).append r27).append r28).append r29), ?_, frame, p30⟩
  rw [List.length_append, len]
  rfl

theorem retire_poll {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (position : t.pc = pcAt s.pc pollSlot)
    (number : t.readReg64 (.gpr 8) = 73) (completion : PollCompletion) (loan : PollLoan s t) :
    Replay s t [.poll t.pc (pollCall t)] [.poll (pollCall t) completion]
      (returnFromTrap t completion.result (completion.memory t)) :=
  .poll completion (fetches e stable position running (by decide +kernel)) (caller_live e position) number loan (.done _)

end Discv5.ShellReceive.ARM64.Linux
