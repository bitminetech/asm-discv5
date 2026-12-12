import Proofs.Discv5ShellReceiveX86_64WindowsPoll

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged writeN_outside read_write_word read_written_byte spillAddress)

open Discv5.ShellNow.X86_64.Windows (Completion homeWrites_frame)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private def stackOperand (disp : Val) : Operand := .mem {base := some .rsp, disp := disp}

private def setCapacity : Instr := ⟨.mov .d (stackOperand 176) (.imm 128), 11⟩
private def pointSender : Instr := ⟨.lea .q .rax {base := some .rsp, disp := 48}, 5⟩
private def saveSender : Instr := ⟨.mov .q (stackOperand 32) (.reg .rax), 5⟩
private def pointLength : Instr := ⟨.lea .q .rax {base := some .rsp, disp := 176}, 8⟩
private def saveLength : Instr := ⟨.mov .q (stackOperand 40) (.reg .rax), 5⟩
private def readDescriptor : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx}), 3⟩
private def pointPayload : Instr := ⟨.lea .q .rdx {base := some .r12, disp := 56}, 5⟩
private def setPacketCapacity : Instr := ⟨.mov .d (.reg .r8) (.imm 1280), 6⟩
private def clearFlags : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩

def receiveInstructions : List Instr :=
  [setCapacity, pointSender, saveSender, pointLength, saveLength, readDescriptor, pointPayload,
    setPacketCapacity, clearFlags]

def receiveState (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => step receiveInstructions[n]! (receiveState s n)

private def receiveOffsets : List Nat := [121, 132, 137, 142, 150, 155, 158, 163, 169, 172]

private def capacityMemory (s : Cpu) : Mem := s.mem.writeSize .d (s.regs.rsp + 176) 128

private def senderMemory (s : Cpu) : Mem :=
  (capacityMemory s).writeSize .q (s.regs.rsp + 32) (s.regs.rsp + 48)

private def lengthMemory (s : Cpu) : Mem :=
  (senderMemory s).writeSize .q (s.regs.rsp + 40) (s.regs.rsp + 176)

private theorem receive_layout (s : Cpu) (live : s.ms = none) (n : Nat) (fit : n ≤ 9) :
    let t := receiveState s n
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 (receiveOffsets[n]! - 121) ∧
      t.mem = (if n = 0 then s.mem else if n < 3 then capacityMemory s
        else if n < 5 then senderMemory s else lengthMemory s) ∧
      t.regs = {s.regs with
        rax := if n < 2 then s.regs.rax else if n < 4 then s.regs.rsp + 48 else s.regs.rsp + 176
        rcx := if n < 6 then s.regs.rcx else (lengthMemory s).readSize .q s.regs.rbx
        rdx := if n < 7 then s.regs.rdx else s.regs.r12 + 56
        r8 := if n < 8 then s.regs.r8 else 1280
        r9 := if n < 9 then s.regs.r9 else 0} := by
  have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  have full (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [receiveState, receiveInstructions, setCapacity, pointSender, saveSender, pointLength,
      saveLength, readDescriptor, pointPayload, setPacketCapacity, clearFlags, stackOperand,
      capacityMemory, senderMemory, lengthMemory, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem,
      Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, full, Ea.addr, Ea.offset,
      receiveOffsets, BitVec.add_assoc, Cpu.setFlags, Cpu.undefBit, Oracle.draw]

private theorem local_write_keeps {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (m : Mem) (value a : Val)
    (off width : Nat) (fits : off + width ≤ 248)
    (outside : ∀ reg ∈ ownerWrites owner, ¬reg.Contains a) :
    (m.writeN (localBase owner + BitVec.ofNat 64 off) value width).read a = m.read a := by
  refine writeN_outside m _ a value width ?_
  intro j hj eq
  obtain ⟨reg, allowed, inReg⟩ := (local_write entry off width fits).1 j hj
  rw [← eq] at inReg
  exact outside reg allowed inReg

private theorem receive_frame {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (sp : s.regs.rsp = localBase owner) (n : Nat) (fit : n ≤ 9) :
    Frame owner (receiveState s n) := by
  intro a outside
  obtain ⟨_, _, mem, _⟩ := receive_layout s live n fit
  rw [mem]
  have capacity : (capacityMemory s).read a = s.mem.read a := by
    change (s.mem.writeN (s.regs.rsp + 176) 128 4).read a = s.mem.read a
    rw [sp]
    exact local_write_keeps entry s.mem 128 a 176 4 (by decide) outside
  have sender : (senderMemory s).read a = (capacityMemory s).read a := by
    change ((capacityMemory s).writeN (s.regs.rsp + 32) (s.regs.rsp + 48) 8).read a = _
    rw [sp]
    exact local_write_keeps entry (capacityMemory s) _ a 32 8 (by decide) outside
  have length : (lengthMemory s).read a = (senderMemory s).read a := by
    change ((senderMemory s).writeN (s.regs.rsp + 40) (s.regs.rsp + 176) 8).read a = _
    rw [sp]
    exact local_write_keeps entry (senderMemory s) _ a 40 8 (by decide) outside
  by_cases empty : n = 0
  · rw [if_pos empty]
    exact stable a outside
  rw [if_neg empty]
  by_cases setup : n < 3
  · rw [if_pos setup]
    exact capacity.trans (stable a outside)
  rw [if_neg setup]
  by_cases later : n < 5
  · rw [if_pos later]
    exact sender.trans (capacity.trans (stable a outside))
  rw [if_neg later]
  exact length.trans (sender.trans (capacity.trans (stable a outside)))

private theorem receive_site (n : Fin 9) :
    let slot : Fin chunks.length := ⟨31 + n.val, by change 31 + n.val < 82; have := n.isLt; omega⟩
    (∀ base, (Site.wrapper slot).pc base = base + BitVec.ofNat 64 receiveOffsets[n.val]!) ∧
      decode (Site.wrapper slot).encoding = some receiveInstructions[n.val]! := by
  intro slot
  have casesN : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 ∨ n.val = 5 ∨ n.val = 6 ∨ n.val = 7 ∨ n.val = 8 := by have := n.isLt; omega
  obtain ⟨n, fit⟩ := n
  rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨fun _ => rfl, rfl⟩

private theorem receive_setup_loan {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (live : s.ms = none)
    (sp : s.regs.rsp = localBase owner) (contextPtr : s.regs.rbx = (context owner).base)
    (n : Nat) (fits : n < 9) : AccessLoan g owner (receiveState s n) receiveInstructions[n]! := by
  obtain ⟨_, _, _, regs⟩ := receive_layout s live n (by omega)
  have contextRead : Reads g owner (context owner).base 8 := by
    have v := entry.regionsValid (context owner) (by simp [stableData])
    refine ⟨fun j hj => ⟨context owner, by simp [ownerReads], ?_⟩,
      fun j hj => entry.reads _ (by simp [stableData]) _
        (offset_in v (i := j) (by change j < 64; omega))⟩
    exact offset_in v (by change j < 64; omega)
  have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [AccessLoan, observe, Discv5.ShellReceive.X86_64.Linux.observe, receiveInstructions,
      setCapacity, pointSender, saveSender, pointLength, saveLength, readDescriptor, pointPayload, setPacketCapacity, clearFlags,
      stackOperand, Ea.addr, Ea.offset, Size.bytes, Regs.get, regs, sp, contextPtr]
  · exact local_write entry 176 4 (by decide)
  · exact local_write entry 32 8 (by decide)
  · exact local_write entry 40 8 (by decide)
  · exact contextRead

def receiveTrace (s : Cpu) (n : Nat) : List Trace :=
  (List.range n).map (fun i => .nativeInstruction (observe (receiveState s i) receiveInstructions[i]!))

theorem receive_setup {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (sp : s.regs.rsp = localBase owner)
    (contextPtr : s.regs.rbx = (context owner).base)
    (pc : s.rip = owner.rip + 121#64) (n : Nat) (fit : n ≤ 9) :
    Replay g api owner socket s none (receiveTrace s n) [] (receiveState s n) none := by
  induction n with
  | zero => exact .done _ _
  | succ n ih =>
    let slot : Fin chunks.length := ⟨31+n, by change 31+n < 82; omega⟩
    have shape := receive_site ⟨n, by omega⟩
    change (∀ base, (Site.wrapper slot).pc base = base + BitVec.ofNat 64 receiveOffsets[n]!) ∧
      decode (Site.wrapper slot).encoding = some receiveInstructions[n]! at shape
    obtain ⟨running, cur, _, _⟩ := receive_layout s live n (by omega)
    have nextPC : (receiveState s n).rip = (Site.wrapper slot).pc owner.rip := by
      rw [cur, pc, shape.1, BitVec.add_assoc, show 121#64 = BitVec.ofNat 64 121 from rfl, ← BitVec.ofNat_add]
      have lower : 121 ≤ receiveOffsets[n]! := by
        have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
        rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [Nat.add_sub_of_le lower]
    have body : (⟨owner.rip, Windows.body.length⟩ : Region) ∈ linkedCode owner := by simp [linkedCode, codeRegions]
    have loaded := stable_loaded entry (receive_frame entry stable live sp n (by omega)) body entry.wrapper
    have next := retire_wrapper (error := none) entry loaded slot running nextPC shape.2
      (receive_setup_loan entry live sp contextPtr n (by omega))
    simpa [receiveTrace, List.range_succ, receiveState] using (ih (by omega)).append next


def receiveAPIState (api : APIs) (owner s : Cpu) : Cpu :=
  let before := receiveState s 9
  let child := enterCallState before (Winsock.receive.site.pc owner.rip) (owner.rip + Winsock.receive.returnOffset)
  child.setRip (Winsock.receive.address api)

theorem receive_enter {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (sp : s.regs.rsp = localBase owner)
    (contextPtr : s.regs.rbx = (context owner).base) (pc : s.rip = owner.rip + 121#64) :
    let before := receiveState s 9
    let out := receiveAPIState api owner s
    ∃ trace, Replay g api owner socket s none trace [] out none ∧ trace.length = 11 ∧
      out.ms = none ∧ out.rip = Winsock.receive.address api ∧
      out.regs.rsp = localBase owner - 8#64 ∧ resume out = owner.rip + Winsock.receive.returnOffset ∧
      Frame owner out ∧ homeLoan g owner out ∧
      (∀ a, ¬(⟨localBase owner - 8#64, 8⟩ : Region).Contains a → out.mem.read a = before.mem.read a) ∧
      before.mem = lengthMemory s ∧
      out.regs.rcx = (lengthMemory s).readSize .q (context owner).base ∧
      out.regs.rdx = s.regs.r12 + 56 ∧ out.regs.r8 = 1280 ∧ out.regs.r9 = 0 ∧
      out.regs.r12 = s.regs.r12 ∧ out.regs.rbp = s.regs.rbp ∧ out.regs.rbx = s.regs.rbx := by
  obtain ⟨running, ips, mem, regs⟩ := receive_layout s live 9 (by decide)
  have stackEq : (receiveState s 9).regs.rsp = localBase owner := by simp [regs, sp]
  have callPC : (receiveState s 9).rip = (Site.wrapper Winsock.receive.callSlot).pc owner.rip := by
    rw [ips, pc, BitVec.add_assoc]
    rfl
  obtain ⟨call, callLive, callPC, callSP, link, frame, home, keep⟩ :=
    winsock_call (pending := none) entry (receive_frame entry stable live sp 9 (by decide))
      .receive running stackEq callPC
  have setup := receive_setup entry stable live sp contextPtr pc 9 (by decide)
  have memEq : (receiveState s 9).mem = lengthMemory s := by simpa only [if_false] using mem
  refine ⟨_, setup.append call, by simp [receiveTrace], callLive, callPC, callSP, link, frame, home, keep, memEq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [receiveAPIState, enterCallState, Cpu.setRip, Cpu.push, Cpu.writeMem, Cpu.setReg, Regs.set, regs, contextPtr, if_false, Nat.reduceLT, Nat.reduceEqDiff]

end Discv5.ShellReceive.X86_64.Windows
