import Proofs.Discv5ShellReceiveX86_64LinuxInterval

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_word_unchanged readN_bit read_written_byte writeN_outside)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def pollDescriptorPointer (u : Cpu) : Val := u.regs.rsp + 136
def loadPollSocket : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rbx}), 3⟩
def storePollSocket : Instr := ⟨.mov .d (.mem {base := some .rsp, disp := 136}) (.reg .rax), 7⟩
def initPollEvents : Instr := ⟨.mov .d (.mem {base := some .rsp, disp := 140}) (.imm 1), 11⟩
def addressPollSocket : Instr := ⟨.lea .q .rdi {base := some .rsp, disp := 136}, 8⟩
def singlePollSocket : Instr := ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩
def noSignalMask : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
def linuxSignalSetSize : Instr := ⟨.mov .d (.reg .r8) (.imm 8), 6⟩
def ppollNumber : Instr := ⟨.mov .d (.reg .rax) (.imm 271), 5⟩

def pollSetupInstructions : List Instr :=
  [loadPollSocket, storePollSocket, initPollEvents, addressPollSocket, singlePollSocket,
    noSignalMask, linuxSignalSetSize, ppollNumber]

def pollSetupState (u : Cpu) : Nat → Cpu
  | 0 => u
  | n + 1 => step pollSetupInstructions[n]! (pollSetupState u n)

def pollSetupTrace (u : Cpu) (n : Nat) : List Observation :=
  (List.range n).map fun k => .user (observe (pollSetupState u k) pollSetupInstructions[k]!)

theorem socket_word {g table socket deadline s u} (e : Entry g table socket deadline s)
    (stable : Frame s u) : u.mem.readSize .q s.regs.rdi = socket.descriptor.toBitVec := by
  rw [← e.socketEncoding]
  apply read_word_unchanged
  intro j fit
  apply stable
  apply e.inputApart (context s) (by simp)
  exact Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp)) (by change j < 64; omega)

theorem poll_layout {s u : Cpu} (pc : u.rip = pcAt s.rip ⟨24, by decide⟩)
    (live : u.ms = none) (socket : Val) (fd : u.mem.readSize .q u.regs.rbx = socket) :
    let encoded := (u.mem.writeSize .d (u.regs.rsp + 136) (socket &&& 4294967295)).writeSize .d (u.regs.rsp + 140) 1
    ∀ n (fit : n ≤ 8),
      let v := pollSetupState u n
      v.rip = pcAt s.rip ⟨24+n, by change 24+n < 89; omega⟩ ∧ v.ms = none ∧
      v.mem = (if n < 2 then u.mem else if n < 3 then u.mem.writeSize .d (u.regs.rsp + 136) (socket &&& 4294967295) else encoded) ∧
      v.regs = {u.regs with
        rax := if n = 8 then 271 else if n = 0 then u.regs.rax else socket
        rdi := if 4 ≤ n then pollDescriptorPointer u else u.regs.rdi
        rsi := if 5 ≤ n then 1 else u.regs.rsi
        r10 := if 6 ≤ n then 0 else u.regs.r10
        r8 := if 7 ≤ n then 8 else u.regs.r8} ∧
      v.flags.df = u.flags.df := by
  dsimp only
  intro n
  induction n with
  | zero =>
    intro _
    simpa [pollSetupState, live] using pc
  | succ n ih =>
    intro fit
    obtain ⟨op, ol, om, og, oflag⟩ := ih (by omega)
    have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [pollSetupState, pollSetupInstructions, loadPollSocket, storePollSocket, initPollEvents,
        addressPollSocket, singlePollSocket, noSignalMask, linuxSignalSetSize, ppollNumber,
        step, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
        Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Regs.get, Regs.set,
        Value.writeView, Value.trunc, Ea.addr, Ea.offset, live, pc, pcAt, offsets, BitVec.add_assoc,
        Flags.logic, Flags.fromResult, fd, pollDescriptorPointer, op, ol, om, og, oflag, Size.mask, full]

theorem poll_trap_replay {g table socket deadline s u} (e : Entry g table socket deadline s)
    (live : u.ms = none) (stable : Frame s u) (pc : u.rip = pcAt s.rip ⟨32, by decide⟩)
    (number : u.regs.rax = 271) (completion : PollCompletion) :
    Replay s.rip (continuation s) s.regs.rsp u [.poll u.rip (pollCall u)]
      [.poll (pollCall u) completion]
      (returnFromTrap u completion.register completion.savedFlags (completion.write u)) := by
  have running : u.rip ≠ continuation s := by
    intro stopped
    exact e.returnOutside (.inl (stopped ▸ (pc.symm ▸ inText e.codeValid ⟨32, by decide⟩)))
  have bytes : fetch u 2 = [0x0f, 0x05] := actual_fetch e stable ⟨32, by decide⟩ pc
  exact .poll completion live running pc bytes number (.done _)

theorem read_written_prefix (m : Mem) (base value : Val) (nr nw : Nat) (small : nw ≤ 8)
    (prefixFits : nr ≤ nw) :
    ((m.writeN base value nw).readN base nr).truncate (8*nr) = value.truncate (8*nr) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 8 * (i / 8) + i % 8 = i := by omega
  have b : i / 8 < nr := by omega
  have bit := readN_bit (m.writeN base value nw) base nr (i/8) (i%8) b (by omega) (by omega)
  rw [h] at bit
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [bit, read_written_byte _ _ _ _ _ (by omega) small,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp [show i % 8 < 8 by omega, h]

theorem poll_store_frame {g table socket deadline s} {u : Cpu} (e : Entry g table socket deadline s)
    (sp : u.regs.rsp = s.regs.rsp - 216) (offset : Nat) (fit : offset + 4 ≤ 216) (value : Val)
    (memory : Mem) (a : Val) (outside : ¬ Writes s a) :
    (memory.writeSize .d (u.regs.rsp + BitVec.ofNat 64 offset) value).read a = memory.read a := by
  unfold Mem.writeSize
  apply writeN_outside
  intro j byte equal
  have inside := stack_span e (width := 216) (off := offset) (i := j) (by decide) (by change j < 4 at byte; omega)
  change (frame s.regs.rsp).Contains (s.regs.rsp - 216 + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) at inside
  rw [← sp] at inside
  exact outside (.inl (equal ▸ inside))

theorem poll_setup_frame {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨24, by decide⟩) (live : u.ms = none)
    (sp : u.regs.rsp = s.regs.rsp - 216) (stable : Frame s u)
    (socketWord : Val) (fd : u.mem.readSize .q u.regs.rbx = socketWord) (n : Nat) (fit : n ≤ 8) :
    Frame s (pollSetupState u n) := by
  intro a outside
  obtain ⟨_, _, mem, _, _⟩ := poll_layout pc live socketWord fd n fit
  change (pollSetupState u n).mem = _ at mem
  rw [mem]
  by_cases n2 : n < 2
  · simpa [n2] using stable a outside
  · by_cases n3 : n < 3
    · rw [if_neg n2, if_pos n3]
      exact (poll_store_frame e sp 136 (by decide) _ u.mem a outside).trans (stable a outside)
    · rw [if_neg n2, if_neg n3]
      exact (poll_store_frame e sp 140 (by decide) 1 _ a outside).trans
        ((poll_store_frame e sp 136 (by decide) _ u.mem a outside).trans (stable a outside))

theorem poll_setup_instruction (n : Nat) (fit : n < 8) :
    instruction ⟨24+n, by change 24+n < 89; omega⟩ = .user pollSetupInstructions[n]! := by
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem poll_arguments_replay {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨24, by decide⟩) (live : u.ms = none)
    (sp : u.regs.rsp = s.regs.rsp - 216) (stable : Frame s u)
    (socketWord : Val) (fd : u.mem.readSize .q u.regs.rbx = socketWord)
    (n : Nat) (fit : n ≤ 8) :
    Replay s.rip (continuation s) s.regs.rsp u (pollSetupTrace u n) [] (pollSetupState u n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    obtain ⟨ip, il, _, _, _⟩ := poll_layout pc live socketWord fd n (by omega)
    have run := ordinary_step e ⟨24+n, by change 24+n < 89; omega⟩ pollSetupInstructions[n]!
      (poll_setup_instruction n (by omega)) il
      (poll_setup_frame e pc live sp stable socketWord fd n (by omega)) ip
      (rfl : step pollSetupInstructions[n]! (pollSetupState u n) = pollSetupState u (n+1))
    simpa [pollSetupTrace, List.range_succ, pollSetupState] using (ih (by omega)).append run

theorem no_slot_overlap (base : Val) (a b i j : Nat)
    (aFit : a+i < 2^64) (bFit : b+j < 2^64) (unequal : a+i ≠ b+j) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 b + BitVec.ofNat 64 j := by
  intro same
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at same
  have parity := congrArg BitVec.toNat same
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt aFit, Nat.mod_eq_of_lt bFit] at parity
  exact unequal parity

theorem poll_memory_image (m : Mem) (base descriptor : Val) :
    let p := m.writeSize .d (base + 136) descriptor
    let q := p.writeSize .d (base + 140) 1
    (q.readSize .d (base + 136)).truncate 32 = descriptor.truncate 32 ∧
      (q.readSize .w (base + 140)).truncate 16 = 1 ∧
      q.readSize .q (base + 144) = m.readSize .q (base + 144) ∧
      q.readSize .q (base + 152) = m.readSize .q (base + 152) := by
  dsimp only
  have word : ((m.writeSize .d (base+136) descriptor).writeSize .d (base+140) 1).readSize .d (base+136) =
      (m.writeSize .d (base+136) descriptor).readSize .d (base+136) := by
    apply Mem.readN_congr
    intro i hi
    apply writeN_outside
    intro j hj
    change i < 4 at hi
    change j < 4 at hj
    exact no_slot_overlap base 136 140 i j (by omega) (by omega) (by omega)
  have unchanged (offset : Nat) (start : 144 ≤ offset) (endOff : offset ≤ 152) :
      ((m.writeSize .d (base+136) descriptor).writeSize .d (base+140) 1).readSize .q
        (base + BitVec.ofNat 64 offset) = m.readSize .q (base + BitVec.ofNat 64 offset) := by
    apply read_word_unchanged
    intro i hi
    rw [show ((m.writeSize .d (base+136) descriptor).writeSize .d (base+140) 1).read
        (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) =
        (m.writeSize .d (base+136) descriptor).read (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) from ?_]
    · apply writeN_outside
      intro j hj
      change j < 4 at hj
      exact no_slot_overlap base offset 136 i j (by omega) (by omega) (by omega)
    · apply writeN_outside
      intro j hj
      change j < 4 at hj
      exact no_slot_overlap base offset 140 i j (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, unchanged 144 (by decide) (by decide), unchanged 152 (by decide) (by decide)⟩
  · rw [word]
    exact read_written_prefix m (base+136) descriptor 4 4 (by decide) (by decide)
  · exact read_written_prefix (m.writeSize .d (base+136) descriptor) (base+140) 1 2 4 (by decide) (by decide)

theorem poll_arguments_exact {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨24, by decide⟩) (live : u.ms = none)
    (sp : u.regs.rsp = s.regs.rsp - 216) (stable : Frame s u) (socketArg : u.regs.rbx = s.regs.rdi)
    (timeoutArg : u.regs.rdx = 0 ∨ u.regs.rdx = secondsPointer u) :
    let v := pollSetupState u 8
    let duration := if u.regs.rdx = 0 then none else
      some (u.mem.readSize .q (secondsPointer u), u.mem.readSize .q (nanosecondsPointer u))
    Replay s.rip (continuation s) s.regs.rsp u (pollSetupTrace u 8) [] v ∧
      v.rip = pcAt s.rip ⟨32, by decide⟩ ∧ v.ms = none ∧ Frame s v ∧ v.regs.rax = 271 ∧
      pollCall v = ⟨271, pollDescriptorPointer u, 1, u.regs.rdx, 0, 8, socket.descriptor.toBitVec.truncate 32, 1, duration⟩ := by
  have fd : u.mem.readSize .q u.regs.rbx = socket.descriptor.toBitVec := by
    rw [socketArg]
    exact socket_word e stable
  obtain ⟨vip, vlive, vmem, vregs, _⟩ := poll_layout pc live _ fd 8 (by decide)
  have replay := poll_arguments_replay e pc live sp stable _ fd 8 (by decide)
  have frame := poll_setup_frame e pc live sp stable _ fd 8 (by decide)
  refine ⟨replay, vip, vlive, frame, ?_, ?_⟩
  · rw [vregs]
    rfl
  change pollCall (pollSetupState u 8) = _
  have mem : (pollSetupState u 8).mem =
      (u.mem.writeSize .d (u.regs.rsp + 136) (socket.descriptor.toBitVec &&& 4294967295)).writeSize .d
        (u.regs.rsp + 140) 1 := by
    simpa only [show ¬ 8 < 2 by decide, show ¬ 8 < 3 by decide, if_false] using vmem
  have bytes := poll_memory_image u.mem u.regs.rsp (socket.descriptor.toBitVec &&& 4294967295)
  obtain ⟨desc, event, sec, nanos⟩ := bytes
  have masked : (socket.descriptor.toBitVec &&& 4294967295).truncate 32 =
      socket.descriptor.toBitVec.truncate 32 := by bv_decide
  have eventAddr : pollDescriptorPointer u + 4 = u.regs.rsp + 140 := by
    simp [pollDescriptorPointer, BitVec.add_assoc]
  have nanosAddr : secondsPointer u + 8 = nanosecondsPointer u := by
    simp [secondsPointer, nanosecondsPointer, BitVec.add_assoc]
  rw [pollCall, vregs, mem]
  simp only [show (8 : Nat) = 8 from rfl, if_true, show 4 ≤ (8 : Nat) by decide, show 5 ≤ (8 : Nat) by decide,
    show 6 ≤ (8 : Nat) by decide, show 7 ≤ (8 : Nat) by decide, eventAddr, event]
  have descField : (((u.mem.writeSize .d (u.regs.rsp + 136) (socket.descriptor.toBitVec &&& 4294967295)).writeSize .d
        (u.regs.rsp + 140) 1).readSize .d (pollDescriptorPointer u)).truncate 32 =
        socket.descriptor.toBitVec.truncate 32 := desc.trans masked
  simp only [descField]
  by_cases zero : u.regs.rdx = 0
  · simp [zero]
  · have timeout := timeoutArg.resolve_left zero
    simp only [zero, if_false]
    simp only [timeout, nanosAddr]
    simp only [secondsPointer, nanosecondsPointer, sec, nanos]

theorem poll_setup_within {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨24, by decide⟩) (live : u.ms = none)
    (fd : u.mem.readSize .q u.regs.rbx = socket.descriptor.toBitVec)
    (sp : u.regs.rsp = s.regs.rsp - 216) (contextPtr : u.regs.rbx = s.regs.rdi)
    {n : Nat} (fit : n ≤ 8) : TraceWithin s (pollSetupTrace u n) := by
  intro obs listed
  obtain ⟨k, member, rfl⟩ := List.mem_map.mp listed
  have small : k < 8 := by have small := List.mem_range.mp member; omega
  obtain ⟨site, _, _, regs, _⟩ := poll_layout pc live _ fd k (by omega)
  have stackWrite (off : Nat) (fits : off + 4 ≤ 216) :
      WritesSpan s (u.regs.rsp + BitVec.ofNat 64 off) 4 := by
    intro i byte
    left
    rw [sp]
    exact stack_span e (width := 216) (by decide) (by omega)
  have contextRead : ReadsSpan s s.regs.rdi 8 := by
    intro i byte
    exact .inr (.inr (.inl (Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp))
      (by change i < 64; omega))))
  have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨parent_fetch_within (slot := ⟨24, by decide⟩) (length := 3) e site (by decide),
      AccessWithin.readOnly (by simp [observe, pollSetupInstructions, loadPollSocket, Ea.addr,
        Ea.offset, Regs.get, Size.bytes, regs, contextPtr]) rfl contextRead⟩
  · exact ⟨parent_fetch_within (slot := ⟨25, by decide⟩) (length := 7) e site (by decide),
      AccessWithin.writeOnly rfl (by simp [observe, pollSetupInstructions, storePollSocket, Ea.addr,
        Ea.offset, Regs.get, Size.bytes, regs]) (stackWrite 136 (by decide))⟩
  · exact ⟨parent_fetch_within (slot := ⟨26, by decide⟩) (length := 11) e site (by decide),
      AccessWithin.writeOnly rfl (by simp [observe, pollSetupInstructions, initPollEvents, Ea.addr,
        Ea.offset, Regs.get, Size.bytes, regs]) (stackWrite 140 (by decide))⟩
  · exact ⟨parent_fetch_within (slot := ⟨27, by decide⟩) (length := 8) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (slot := ⟨28, by decide⟩) (length := 5) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (slot := ⟨29, by decide⟩) (length := 3) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (slot := ⟨30, by decide⟩) (length := 6) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (slot := ⟨31, by decide⟩) (length := 5) e site (by decide), AccessWithin.noData rfl rfl⟩

end Discv5.ShellReceive.X86_64.Linux
