import Proofs.Discv5ShellReceiveX86_64LinuxDispatch

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def senderLengthPointer (u : Cpu) : Val := u.regs.rsp + 128
def storeSenderCapacity : Instr := ⟨.mov .d (.mem {base := some .rsp, disp := 128}) (.imm 128), 11⟩
def loadRecvSocket : Instr := ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx}), 3⟩
def receiveBuffer : Instr := ⟨.lea .q .rsi {base := some .r12, disp := 56}, 5⟩
def receiveCapacity : Instr := ⟨.mov .d (.reg .rdx) (.imm 1280), 5⟩
def nonblockingReceive : Instr := ⟨.mov .d (.reg .r10) (.imm 64), 6⟩
def senderPointer : Instr := ⟨.mov .q (.reg .r8) (.reg .rsp), 3⟩
def addressSenderLength : Instr := ⟨.lea .q .r9 {base := some .rsp, disp := 128}, 8⟩
def recvfromNumber : Instr := ⟨.mov .d (.reg .rax) (.imm 45), 5⟩

def recvSetupInstructions : List Instr :=
  [storeSenderCapacity, loadRecvSocket, receiveBuffer, receiveCapacity, nonblockingReceive,
    senderPointer, addressSenderLength, recvfromNumber]

def recvSetupState (u : Cpu) : Nat → Cpu
  | 0 => u
  | n + 1 => step recvSetupInstructions[n]! (recvSetupState u n)

def recvSetupTrace (u : Cpu) (n : Nat) : List Observation :=
  (List.range n).map fun k => .user (observe (recvSetupState u k) recvSetupInstructions[k]!)

theorem recv_layout {s u : Cpu} (pc : u.rip = pcAt s.rip ⟨46, by decide⟩)
    (live : u.ms = none) (socket : Val) (fd : (u.mem.writeSize .d (u.regs.rsp + 128#64) 128#64).readSize .q u.regs.rbx = socket) :
    ∀ n (fit : n ≤ 8),
      let v := recvSetupState u n
      v.rip = pcAt s.rip ⟨46+n, by change 46+n < 89; omega⟩ ∧ v.ms = none ∧
      v.mem = (if n = 0 then u.mem else u.mem.writeSize .d (senderLengthPointer u) 128) ∧
      v.regs = {u.regs with
        rax := if n = 8 then 45 else u.regs.rax
        rdi := if 2 ≤ n then socket else u.regs.rdi
        rsi := if 3 ≤ n then u.regs.r12 + 56 else u.regs.rsi
        rdx := if 4 ≤ n then 1280 else u.regs.rdx
        r10 := if 5 ≤ n then 64 else u.regs.r10
        r8 := if 6 ≤ n then u.regs.rsp else u.regs.r8
        r9 := if 7 ≤ n then senderLengthPointer u else u.regs.r9} ∧
      v.flags.df = u.flags.df := by
  intro n
  induction n with
  | zero =>
    intro _
    simpa [recvSetupState, live] using pc
  | succ n ih =>
    intro fit
    obtain ⟨op, ol, om, og, oflag⟩ := ih (by omega)
    have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [recvSetupState, recvSetupInstructions, storeSenderCapacity, loadRecvSocket, receiveBuffer,
        receiveCapacity, nonblockingReceive, senderPointer, addressSenderLength, recvfromNumber,
        step, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
        Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Regs.get, Regs.set,
        Value.writeView, Value.trunc, Ea.addr, Ea.offset, live, pc, pcAt, offsets, BitVec.add_assoc,
        Flags.logic, Flags.fromResult, fd, senderLengthPointer, op, ol, om, og, oflag, Size.mask, full]

theorem recv_setup_frame {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨46, by decide⟩) (live : u.ms = none)
    (sp : u.regs.rsp = s.regs.rsp - 216) (stable : Frame s u)
    (socketWord : Val) (fd : (u.mem.writeSize .d (u.regs.rsp + 128#64) 128#64).readSize .q u.regs.rbx = socketWord) (n : Nat) (fit : n ≤ 8) :
    Frame s (recvSetupState u n) := by
  intro a outside
  obtain ⟨_, _, mem, _, _⟩ := recv_layout pc live socketWord fd n fit
  change (recvSetupState u n).mem = _ at mem
  rw [mem]
  by_cases zero : n = 0
  · simpa [zero] using stable a outside
  · rw [if_neg zero]
    exact (poll_store_frame e sp 128 (by decide) 128 u.mem a outside).trans (stable a outside)

theorem recv_setup_instruction (n : Nat) (fit : n < 8) :
    instruction ⟨46+n, by change 46+n < 89; omega⟩ = .user recvSetupInstructions[n]! := by
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem recv_arguments_replay {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨46, by decide⟩) (live : u.ms = none)
    (sp : u.regs.rsp = s.regs.rsp - 216) (stable : Frame s u)
    (socketWord : Val) (fd : (u.mem.writeSize .d (u.regs.rsp + 128#64) 128#64).readSize .q u.regs.rbx = socketWord)
    (n : Nat) (fit : n ≤ 8) :
    Replay s.rip (continuation s) s.regs.rsp u (recvSetupTrace u n) [] (recvSetupState u n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    obtain ⟨ip, il, _, _, _⟩ := recv_layout pc live socketWord fd n (by omega)
    have run := ordinary_step e ⟨46+n, by change 46+n < 89; omega⟩ recvSetupInstructions[n]!
      (recv_setup_instruction n (by omega)) il
      (recv_setup_frame e pc live sp stable socketWord fd n (by omega)) ip
      (rfl : step recvSetupInstructions[n]! (recvSetupState u n) = recvSetupState u (n+1))
    simpa [recvSetupTrace, List.range_succ, recvSetupState] using (ih (by omega)).append run

theorem recv_arguments_exact {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨46, by decide⟩) (live : u.ms = none)
    (sp : u.regs.rsp = s.regs.rsp - 216) (stable : Frame s u)
    (socketArg : u.regs.rbx = s.regs.rdi) (eventArg : u.regs.r12 = s.regs.rdx) :
    let v := recvSetupState u 8
    Replay s.rip (continuation s) s.regs.rsp u (recvSetupTrace u 8) [] v ∧
      v.rip = pcAt s.rip ⟨54, by decide⟩ ∧ v.ms = none ∧ Frame s v ∧ v.regs.rax = 45 ∧
      recvCall v = ⟨45, socket.descriptor.toBitVec, s.regs.rdx + 56, 1280, 64,
        u.regs.rsp, senderLengthPointer u, 128⟩ := by
  have fd : (u.mem.writeSize .d (u.regs.rsp + 128#64) 128#64).readSize .q u.regs.rbx = socket.descriptor.toBitVec := by
    rw [socketArg, ← e.socketEncoding]
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro k within
    have inside : (context s).Contains (s.regs.rdi + BitVec.ofNat 64 k) :=
      Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp)) (by change k < 64; omega)
    have outside := e.inputApart (context s) (by simp) _ inside
    exact (poll_store_frame e sp 128 (by decide) 128 u.mem _ outside).trans (stable _ outside)
  obtain ⟨vip, vlive, vmem, vregs, _⟩ := recv_layout pc live _ fd 8 (by decide)
  have replay := recv_arguments_replay e pc live sp stable _ fd 8 (by decide)
  have frame := recv_setup_frame e pc live sp stable _ fd 8 (by decide)
  refine ⟨replay, vip, vlive, frame, ?_, ?_⟩
  · rw [vregs]
    rfl
  change recvCall (recvSetupState u 8) = _
  have mem : (recvSetupState u 8).mem = u.mem.writeSize .d (senderLengthPointer u) 128 := by
    simpa only [show ¬ (8 : Nat) = 0 by decide, if_false] using vmem
  have cap : ((u.mem.writeSize .d (senderLengthPointer u) 128).readSize .d
      (senderLengthPointer u)).truncate 32 = 128 :=
    read_written_prefix u.mem (senderLengthPointer u) 128 4 4 (by decide) (by decide)
  rw [recvCall, vregs, mem]
  simp [eventArg, cap]
  exact cap

theorem recv_trap_replay {g table socket deadline s u} (e : Entry g table socket deadline s)
    (live : u.ms = none) (stable : Frame s u) (pc : u.rip = pcAt s.rip ⟨54, by decide⟩)
    (number : u.regs.rax = 45) (completion : ReceiveCompletion) :
    Replay s.rip (continuation s) s.regs.rsp u [.recv u.rip (recvCall u)]
      [.receive (recvCall u) completion]
      (returnFromTrap u completion.register completion.savedFlags (completion.write u)) := by
  have running : u.rip ≠ continuation s := by
    intro stopped
    exact e.returnOutside (.inl (stopped ▸ (pc.symm ▸ inText e.codeValid ⟨54, by decide⟩)))
  have bytes : fetch u 2 = [0x0f, 0x05] := actual_fetch e stable ⟨54, by decide⟩ pc
  exact .recv completion live running pc bytes number (.done _)

def recvStatusBranch : Instr := ⟨.jcc .ae 71, 2⟩
def recvStatusAfter (u : Cpu) : Cpu := step compareNativeStatus u
def dispatchRecvStatus (u : Cpu) : Cpu := step recvStatusBranch (recvStatusAfter u)

theorem recv_status_route {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨55, by decide⟩) (live : u.ms = none) (stable : Frame s u) :
    let t := recvStatusAfter u
    let v := {t with rip := (if errorFloor.toNat ≤ u.regs.rax.toNat then pcAt s.rip ⟨75, by decide⟩ else pcAt s.rip ⟨57, by decide⟩)}
    Replay s.rip (continuation s) s.regs.rsp u
      [.user (observe u compareNativeStatus), .user (observe t recvStatusBranch)] [] v ∧
      v.mem = u.mem ∧ v.regs = u.regs ∧ v.ms = none ∧ v.flags.df = u.flags.df ∧
      TraceWithin s [.user (observe u compareNativeStatus), .user (observe t recvStatusBranch)] := by
  have a : recvStatusAfter u = {u with
      rip := pcAt s.rip ⟨56, by decide⟩
      flags := Flags.sub .q u.regs.rax errorFloor u.flags} := by
    rw [recvStatusAfter, compare_status u live, pc]
    simp [pcAt, offsets, BitVec.add_assoc]
  have runA : Replay s.rip (continuation s) s.regs.rsp u [.user (observe u compareNativeStatus)] [] (recvStatusAfter u) :=
    ordinary_step e ⟨55, by decide⟩ _ rfl live stable pc rfl
  have runB := conditional_step e (u := recvStatusAfter u) ⟨56, by decide⟩
    ⟨75, by decide⟩ ⟨57, by decide⟩ .ae 71 2 rfl
    (by simp [pcAt, offsets, BitVec.add_assoc]) (by simp [pcAt, offsets, BitVec.add_assoc])
    (by rw [a]) (by simpa [a]) (by simpa [Frame, a] using stable)
  refine ⟨?_, ?_⟩
  · have selected : Cc.ae.eval (recvStatusAfter u).flags = decide (errorFloor.toNat ≤ u.regs.rax.toNat) := by
      rw [a]
      exact jae_sub _ _ _
    rw [selected] at runB
    simpa [recvStatusBranch] using runA.append runB
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [a]
    · simp [a]
    · simp [a, live]
    · simp [a, Flags.sub, Flags.fromResult]
    · intro obs listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl
      · exact ⟨parent_fetch_within (length := 6) e pc (by decide), AccessWithin.noData rfl rfl⟩
      · have atBranch : (recvStatusAfter u).rip = pcAt s.rip ⟨56, by decide⟩ := by rw [a]
        exact ⟨parent_fetch_within (length := 2) e atBranch (by decide), AccessWithin.noData rfl rfl⟩

theorem recv_setup_within {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨46, by decide⟩) (live : u.ms = none)
    (fd : (u.mem.writeSize .d (u.regs.rsp + 128#64) 128#64).readSize .q u.regs.rbx = socket.descriptor.toBitVec)
    (sp : u.regs.rsp = s.regs.rsp - 216) (contextPtr : u.regs.rbx = s.regs.rdi)
    {n : Nat} (fit : n ≤ 8) : TraceWithin s (recvSetupTrace u n) := by
  intro obs listed
  obtain ⟨k, member, rfl⟩ := List.mem_map.mp listed
  have small : k < 8 := by have small := List.mem_range.mp member; omega
  obtain ⟨site, _, _, regs, _⟩ := recv_layout pc live _ fd k (by omega)
  have stackWrite : WritesSpan s (u.regs.rsp + 128) 4 := by
    intro i byte
    left
    rw [sp]
    exact stack_span e (width := 216) (off := 128) (by decide) (by omega)
  have contextRead : ReadsSpan s s.regs.rdi 8 := by
    intro i byte
    exact .inr (.inr (.inl (Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp))
      (by change i < 64; omega))))
  have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨parent_fetch_within (slot := ⟨46, by decide⟩) (length := 11) e site (by decide),
      AccessWithin.writeOnly rfl (by simp [observe, recvSetupInstructions, storeSenderCapacity, Ea.addr,
        Ea.offset, Regs.get, Size.bytes, regs]) stackWrite⟩
  · exact ⟨parent_fetch_within (slot := ⟨47, by decide⟩) (length := 3) e site (by decide),
      AccessWithin.readOnly (by simp [observe, recvSetupInstructions, loadRecvSocket, Ea.addr,
        Ea.offset, Regs.get, Size.bytes, regs, contextPtr]) rfl contextRead⟩
  · exact ⟨parent_fetch_within (slot := ⟨48, by decide⟩) (length := 5) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (slot := ⟨49, by decide⟩) (length := 5) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (slot := ⟨50, by decide⟩) (length := 6) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (slot := ⟨51, by decide⟩) (length := 3) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (slot := ⟨52, by decide⟩) (length := 8) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (slot := ⟨53, by decide⟩) (length := 5) e site (by decide), AccessWithin.noData rfl rfl⟩

end Discv5.ShellReceive.X86_64.Linux
