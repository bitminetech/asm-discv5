import Proofs.Discv5ShellReceiveARM64LinuxConfirm

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def recvCapacity (t : State) : State := (t.writeReg32 (.gpr 9) 128).advancePC
def recvCapacityWord (t : State) : State := storeLocal32 (recvCapacity t) 192 9
def recvDescriptor (socket : Socket) (t : State) : State :=
  ((recvCapacityWord t).writeReg64 .x0 socket.descriptor.toBitVec).advancePC
def recvData (socket : Socket) (t : State) : State :=
  ((recvDescriptor socket t).writeReg64 .x1 (t.readReg64 (.gpr 21) + 56)).advancePC
def recvLimit (socket : Socket) (t : State) : State :=
  ((recvData socket t).writeReg64 .x2 1280).advancePC
def recvNonblocking (socket : Socket) (t : State) : State :=
  ((recvLimit socket t).writeReg64 (.gpr 3) 64).advancePC
def recvAddr (socket : Socket) (t : State) : State :=
  ((recvNonblocking socket t).writeReg64 (.gpr 4) (t.sp + 64)).advancePC
def recvLength (socket : Socket) (t : State) : State :=
  ((recvAddr socket t).writeReg64 (.gpr 5) (t.sp + 192)).advancePC
def readyReceive (socket : Socket) (t : State) : State :=
  ((recvLength socket t).writeReg64 (.gpr 8) 207).advancePC

private theorem recv_stage_descriptor {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (stack : t.sp = localBase s)
    (contextAddress : t.readReg64 (.gpr 19) = (context s).base)
    (pc : t.pc = pcAt s.pc 44) :
    ∃ trace, Replay s t trace [] (recvDescriptor socket t) ∧
      trace.length = 3 ∧ Frame s (recvDescriptor socket t) ∧ (recvDescriptor socket t).pc = pcAt s.pc 47 := by
  have capacity := retire e stable (i := 44) pc running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W32 .MOVZ (.gpr 9) 128 0) t = recvCapacity t from rfl)
  have p45 : (recvCapacity t).pc = pcAt s.pc 45 := by
    change t.pc + 4#64 = _
    rw [pc]
    exact pc_step (by decide)
  obtain ⟨store, memory⟩ := local_store32 e (t := recvCapacity t) stable running stack p45
    192 (by decide) 9 (by decide +kernel)
  have p46 : (recvCapacityWord t).pc = pcAt s.pc 46 := by
    change (recvCapacity t).pc + 4#64 = _
    rw [p45]
    exact pc_step (by decide)
  obtain ⟨trace, filed, filedLen⟩ := descriptor_load e (t := recvCapacityWord t) memory running
    contextAddress p46 0 (by decide +kernel)
  have p47 : (recvDescriptor socket t).pc = pcAt s.pc 47 := by
    change (recvCapacityWord t).pc + 4#64 = _
    rw [p46]
    exact pc_step (by decide)
  refine ⟨_, (capacity.append store).append filed, ?_, memory, p47⟩
  simp only [List.length_append, List.length_cons, List.length_nil, filedLen]

theorem setup_receive {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (stack : t.sp = localBase s)
    (contextAddress : t.readReg64 (.gpr 19) = (context s).base)
    (pc : t.pc = pcAt s.pc 44) :
    ∃ trace, Replay s t trace [] (readyReceive socket t) ∧
      trace.length = 9 ∧ Frame s (readyReceive socket t) ∧ (readyReceive socket t).pc = pcAt s.pc receiveSlot := by
  obtain ⟨trace, pre, preLen, memory, p47⟩ := recv_stage_descriptor e stable running stack contextAddress pc
  have p48 : (recvData socket t).pc = pcAt s.pc 48 := by
    change (recvDescriptor socket t).pc + 4#64 = _
    rw [p47]
    exact pc_step (by decide)
  have p49 : (recvLimit socket t).pc = pcAt s.pc 49 := by
    change (recvData socket t).pc + 4#64 = _
    rw [p48]
    exact pc_step (by decide)
  have p50 : (recvNonblocking socket t).pc = pcAt s.pc 50 := by
    change (recvLimit socket t).pc + 4#64 = _
    rw [p49]
    exact pc_step (by decide)
  have p51 : (recvAddr socket t).pc = pcAt s.pc 51 := by
    change (recvNonblocking socket t).pc + 4#64 = _
    rw [p50]
    exact pc_step (by decide)
  have p52 : (recvLength socket t).pc = pcAt s.pc 52 := by
    change (recvAddr socket t).pc + 4#64 = _
    rw [p51]
    exact pc_step (by decide)
  have p53 : (readyReceive socket t).pc = pcAt s.pc receiveSlot := by
    change (recvLength socket t).pc + 4#64 = _
    rw [p52]
    exact pc_step (by decide)
  have data : (userProgram s.pc).evalInst (.addSubImm .W64 .ADD .x1 (.gpr 21) 56 false) (recvDescriptor socket t) =
      recvData socket t := Discv5.Bucket.ARM64.add_imm s.pc (recvDescriptor socket t) .x1 (.gpr 21) 56
  have addr : (userProgram s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 4) .sp 64 false) (recvNonblocking socket t) =
      recvAddr socket t := Discv5.Bucket.ARM64.add_imm s.pc (recvNonblocking socket t) (.gpr 4) .sp 64
  have length : (userProgram s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 5) .sp 192 false) (recvAddr socket t) =
      recvLength socket t := Discv5.Bucket.ARM64.add_imm s.pc (recvAddr socket t) (.gpr 5) .sp 192
  have r47 := retire e (u := recvDescriptor socket t) memory p47 running (by decide +kernel) (by decide) data
  have r48 := retire e (u := recvData socket t) memory p48 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ .x2 1280 0) (recvData socket t) = recvLimit socket t from rfl)
  have r49 := retire e (u := recvLimit socket t) memory p49 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 3) 64 0) (recvLimit socket t) = recvNonblocking socket t from rfl)
  have r50 := retire e (u := recvNonblocking socket t) memory p50 running (by decide +kernel) (by decide) addr
  have r51 := retire e (u := recvAddr socket t) memory p51 running (by decide +kernel) (by decide) length
  have r52 := retire e (u := recvLength socket t) memory p52 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 8) 207 0) (recvLength socket t) = readyReceive socket t from rfl)
  refine ⟨_, pre.append (((((r47.append r48).append r49).append r50).append r51).append r52), ?_, memory, p53⟩
  rw [List.length_append, preLen]
  rfl

theorem retire_recv {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (position : t.pc = pcAt s.pc receiveSlot)
    (number : t.readReg64 (.gpr 8) = 207) (completion : ReceiveCompletion) (loan : ReceiveLoan s t) :
    Replay s t [.receive t.pc (receiveCall t)] [.receive (receiveCall t) completion]
      (returnFromTrap t completion.result (completion.memory t)) :=
  .receive completion (fetches e stable position running (by decide +kernel)) (caller_live e position)
    number loan (.done _)

end Discv5.ShellReceive.ARM64.Linux
