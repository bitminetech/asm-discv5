import Proofs.Discv5ShellReceiveX86_64WindowsPoll
import Proofs.Discv5ShellReceiveX86_64WindowsPacket
import Proofs.Discv5ShellReceiveX86_64LinuxDeliveryMemory
import Proofs.Discv5ShellReceiveX86_64LinuxPoll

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

theorem receive_direction (api : APIs) (owner s : Cpu) (live : s.ms = none)
    (registers : Completion) (status : BitVec 32) (m : Mem) :
    (nativeReturn registers status m (receiveAPIState api owner s)).flags.df = s.flags.df := by
  change (receiveState s 9).flags.df = s.flags.df
  simp [receiveState, receiveInstructions, setCapacity, pointSender, saveSender, pointLength,
    saveLength, readDescriptor, pointPayload, setPacketCapacity, clearFlags, stackOperand,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Regs.get, Regs.set, Value.writeView,
    Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setFlags, Cpu.undefBit, Oracle.draw, Flags.logic, Flags.fromResult]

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


private theorem read_length_apart (s : Cpu) (m : Mem) (offset : Nat) (ptr : Val) (small : offset + 8 ≤ 176) :
      (m.writeSize .q (s.regs.rsp + BitVec.ofNat 64 offset) ptr).readSize .d (s.regs.rsp + 176) =
        m.readSize .d (s.regs.rsp + 176) := by
  apply Mem.readN_congr
  intro i hi
  refine writeN_outside m _ _ ptr 8 ?_
  intro j hj eq
  have same := (BitVec.add_right_inj s.regs.rsp).mp (by
    simpa only [BitVec.add_assoc] using eq :
    s.regs.rsp + (176#64 + BitVec.ofNat 64 i) =
      s.regs.rsp + (BitVec.ofNat 64 offset + BitVec.ofNat 64 j))
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add] at same
  have nat := congrArg BitVec.toNat same
  change i < 4 at hi
  simp only [BitVec.toNat_ofNat] at nat
  rw [Nat.mod_eq_of_lt (by omega : 176 + i < 2^64),
    Nat.mod_eq_of_lt (by omega : offset + j < 2^64)] at nat
  omega

private theorem length_word_keeps (s : Cpu) :
    ((lengthMemory s).readSize .d (s.regs.rsp + 176)).truncate 32 = 128 := by
  have undoLength : (lengthMemory s).readSize .d (s.regs.rsp + 176) =
      (senderMemory s).readSize .d (s.regs.rsp + 176) :=
    read_length_apart s (senderMemory s) 40 (s.regs.rsp + 176) (by decide)
  have undoSender : (senderMemory s).readSize .d (s.regs.rsp + 176) =
      (capacityMemory s).readSize .d (s.regs.rsp + 176) :=
    read_length_apart s (capacityMemory s) 32 (s.regs.rsp + 48) (by decide)
  have written : ((capacityMemory s).readSize .d (s.regs.rsp + 176)).truncate 32 = 128 := by
    let addr := s.regs.rsp + 176
    change ((s.mem.writeN addr 128 4).readN addr 4).truncate (8 * 4) = (128 : Val).truncate (8 * 4)
    exact Discv5.ShellReceive.X86_64.Linux.read_written_prefix s.mem addr 128 4 4 (by decide) (by decide)
  exact (congrArg (BitVec.truncate 32) (undoLength.trans undoSender)).trans written

theorem receive_arguments {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (sp : s.regs.rsp = localBase owner)
    (contextPtr : s.regs.rbx = (context owner).base) (pc : s.rip = owner.rip + 121#64)
    (eventPtr : s.regs.r12 = (event owner).base) :
    let call := receiveAPIState api owner s
    (receiveCall call).arguments socket ∧ receiveLoan g owner call ∧
      (receiveCall call).payload = (event owner).base + 56 ∧
      (receiveCall call).sender = localBase owner + 48 ∧
      (receiveCall call).senderLength = localBase owner + 176 := by
  let call := receiveAPIState api owner s
  obtain ⟨_, _, _, _, _, callSP, _, _, home, keep, beforeMem, rcx, rdx, r8, r9, _, _, _⟩ :=
    receive_enter entry stable live sp contextPtr pc
  have keeps (off width : Nat) (fit : off + width ≤ 248) :
      call.mem.readN (s.regs.rsp + BitVec.ofNat 64 off) width =
        (lengthMemory s).readN (s.regs.rsp + BitVec.ofNat 64 off) width := by
    apply Mem.readN_congr
    intro i inside
    rw [← beforeMem]
    apply keep
    rw [sp]
    exact local_above_link entry (by omega : off + i < 248)
  have senderRead : (receiveCall call).sender = localBase owner + 48 := by
    change call.mem.readSize .q (call.regs.rsp + 40) = _
    rw [callSP, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    change call.mem.readSize .q (localBase owner + 32) = _
    rw [← sp]
    change call.mem.readN (s.regs.rsp + BitVec.ofNat 64 32) 8 = _
    rw [keeps 32 8 (by decide)]
    unfold lengthMemory
    change ((senderMemory s).writeSize .q (s.regs.rsp + BitVec.ofNat 64 40) _).readSize .q
      (s.regs.rsp + BitVec.ofNat 64 32) = _
    rw [Discv5.ShellReceive.X86_64.Linux.read_word_disjoint _ _ _ 32 40 (by decide)
      (fun i hi j hj => by omega)]
    exact read_write_word _ _ _
  have lengthRead : (receiveCall call).senderLength = localBase owner + 176 := by
    change call.mem.readSize .q (call.regs.rsp + 48) = _
    rw [callSP, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    change call.mem.readSize .q (localBase owner + 40) = _
    rw [← sp]
    change call.mem.readN (s.regs.rsp + BitVec.ofNat 64 40) 8 = _
    rw [keeps 40 8 (by decide)]
    exact read_write_word _ _ _
  have capacityRead : (receiveCall call).senderCapacity = 128 := by
    change (call.mem.readSize .d (receiveCall call).senderLength).truncate 32 = _
    rw [lengthRead, ← sp]
    change (call.mem.readN (s.regs.rsp + BitVec.ofNat 64 176) 4).truncate 32 = _
    rw [keeps 176 4 (by decide)]
    exact length_word_keeps s
  have payload : (receiveCall call).payload = (event owner).base + 56 := by
    change call.regs.rdx = _
    exact rdx.trans (congrArg (· + 56) eventPtr)
  have descriptor : (receiveCall call).descriptor = socket.descriptor.toBitVec := by
    change call.regs.rcx = _
    rw [rcx, ← entry.descriptor, ← beforeMem]
    apply read_word_unchanged
    intro j jf
    apply receive_frame entry stable live sp 9 (by decide)
    intro target wt
    apply entry.immutable (context owner) (by simp [stableData]) target wt
    exact offset_in (entry.regionsValid _ (by simp [stableData])) (by change j < 64; omega)
  have cap : (receiveCall call).capacity.toNat = packetCapacity := by
    change (call.regs.r8.truncate 32).toNat = _
    rw [r8]
    rfl
  have flags : (receiveCall call).flags = 0 := by
    change call.regs.r9.truncate 32 = _
    rw [r9]
    rfl
  refine ⟨⟨descriptor, cap, flags, by rw [capacityRead]; rfl⟩,
    ⟨home, ?_, ?_, ?_, ?_, ?_⟩, payload, senderRead, lengthRead⟩
  · rw [callSP, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact local_read entry 32 16 (by decide)
  · rw [payload]
    have writable : event owner ∈ ownerWrites owner := by simp [ownerWrites]
    exact ⟨fun i hi => ⟨event owner, writable, event_contains entry 56 packetCapacity (by decide) hi⟩,
      fun i hi => entry.writes _ writable _ (event_contains entry 56 packetCapacity (by decide) hi)⟩
  · rw [senderRead]
    exact local_write entry 48 senderCapacity (by decide)
  · rw [lengthRead]
    exact local_read entry 176 4 (by decide)
  · rw [lengthRead]
    exact local_write entry 176 4 (by decide)

private theorem patch_keeps (m : Mem) (addr a : Val) (patches : List (Nat × UInt8))
    (apart : ∀ pair ∈ patches, a ≠ addr + BitVec.ofNat 64 pair.1) :
    (writeBytes m addr patches).read a = m.read a := by
  induction patches generalizing m with
  | nil => rfl
  | cons p rest ih =>
    change (writeBytes (m.write (addr + BitVec.ofNat 64 p.1) p.2.toBitVec) addr rest).read a = _
    rw [ih _ (fun pair listed => apart pair (by simp [listed]))]
    exact Mem.read_write_ne _ _ _ _ (apart p (by simp))

theorem receive_memory_keeps {socket : Socket} (c : ReceiveCompletion socket) (s : Cpu) (a : Val)
    (payload : ∀ i < packetCapacity, a ≠ (receiveCall s).payload + BitVec.ofNat 64 i)
    (sender : ∀ i < senderCapacity, a ≠ (receiveCall s).sender + BitVec.ofNat 64 i)
    (length : ∀ i < 4, a ≠ (receiveCall s).senderLength + BitVec.ofNat 64 i) :
    (receiveMemory c s).read a = s.mem.read a := by
  let args := receiveCall s
  let data := writeBytes s.mem args.payload c.payloadPatches
  let address := writeBytes data args.sender (c.senderPatches.map fun (i,b) => (i.val, b))
  have dataKept : data.read a = s.mem.read a :=
    patch_keeps s.mem args.payload a c.payloadPatches (fun p member => payload p.1 (c.payload_offsets p member))
  have addressKept : address.read a = data.read a := by
    apply patch_keeps
    intro p member
    obtain ⟨pair, _, rfl⟩ := List.mem_map.mp member
    exact sender pair.1.val pair.1.isLt
  have lengthKept :
      (c.senderLength.elim address (fun len => address.writeSize .d args.senderLength (len.zeroExtend 64))).read a =
         address.read a := by
    cases c.senderLength with
    | none => rfl
    | some len =>
      change (address.writeN args.senderLength (len.zeroExtend 64) 4).read a = _
      exact writeN_outside address _ a _ 4 length
  exact lengthKept.trans (addressKept.trans dataKept)

theorem receive_native_return {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (sp : s.regs.rsp = localBase owner)
    (contextPtr : s.regs.rbx = (context owner).base) (pc : s.rip = owner.rip + 121#64)
    (eventPtr : s.regs.r12 = (event owner).base) (saved : SavedRegisters owner s)
    (registers : Completion) (c : ReceiveCompletion socket)
    (senderValid : receiveSenderValid (receiveAPIState api owner s) c) :
    let call := receiveAPIState api owner s
    let out := nativeReturn registers c.status (receiveMemory c call) call
    ∃ trace,
      Replay g api owner socket s none trace [.receive (receiveCall call) c registers] out c.lastError ∧
      (receiveCall call).arguments socket ∧ trace.length = 12 ∧
      out.ms = none ∧ out.rip = owner.rip + 0xb1 ∧ out.regs.rsp = localBase owner ∧
      out.regs.rax.truncate 32 = c.status ∧ Frame owner out ∧ SavedRegisters owner out ∧
      out.regs.r12 = (event owner).base := by
  let call := receiveAPIState api owner s
  let out := nativeReturn registers c.status (receiveMemory c call) call
  obtain ⟨_, setup, steps, running, here, callSP, link, frame, _, keep, beforeMem, _, _, _, _, r12, _, _⟩ :=
    receive_enter entry stable live sp contextPtr pc
  obtain ⟨args, loan, payload, sender, length⟩ := receive_arguments entry stable live sp contextPtr pc eventPtr
  have apiStep : Replay g api owner socket call none
      [.receive call.rip (receiveCall call) c.publicPayloadOffsets
        (c.senderPatches.map fun (i, _) => i.val) (homeOffsets registers)]
      [.receive (receiveCall call) c registers] out c.lastError :=
    .receive registers c running here link callSP args loan senderValid (.done _ _)
  have retSP : out.regs.rsp = localBase owner := by
    change call.regs.rsp + 8#64 = _
    rw [callSP]
    exact BitVec.sub_add_cancel _ _
  have result : out.regs.rax.truncate 32 = c.status := by
    change (registers.rax.extractLsb' 32 32 ++ c.status).truncate 32 = _
    generalize registers.rax.extractLsb' 32 32 = hi
    generalize c.status = lo
    bv_decide
  have retFrame : Frame owner out := by
    intro a outside
    have apart (ptr : Val) (width : Nat) (owns : Writes g owner ptr width) :
        ∀ i < width, a ≠ ptr + BitVec.ofNat 64 i := by
      intro i hi eq
      obtain ⟨reg, member, covers⟩ := owns.1 i hi
      exact outside _ member (eq ▸ covers)
    change (registers.writeHome call.regs.rsp (receiveMemory c call)).read a = _
    rw [homeWrites_frame]
    · exact (receive_memory_keeps c call a (apart _ _ loan.2.2.1)
        (apart _ _ loan.2.2.2.1) (apart _ _ loan.2.2.2.2.2)).trans (frame a outside)
    · intro j
      exact apart _ _ loan.1.2 j.val j.isLt
  have retSaved : SavedRegisters owner out := by
    intro k kf
    apply Eq.trans _ (saved k kf)
    apply read_word_unchanged
    intro j jf
    let a := spillAddress owner (k+1) + BitVec.ofNat 64 j
    change (registers.writeHome call.regs.rsp (receiveMemory c call)).read a = s.mem.read a
    have away (off i : Nat) (fit : off + i < 200) :
        a ≠ localBase owner + BitVec.ofNat 64 off + BitVec.ofNat 64 i :=
      saved_byte_above_local owner kf jf fit
    rw [homeWrites_frame]
    · have received := receive_memory_keeps c call a
        (by
          rw [payload]
          intro i hi eq
          have inside := event_contains entry 56 packetCapacity (by decide) hi
          exact entry.separate _ (spill_in_stack entry (by omega) (by omega) jf) (eq ▸ inside))
        (by
          rw [sender]
          intro i hi
          change i < 128 at hi
          exact away 48 i (by omega))
        (by
          rw [length]
          intro i hi
          exact away 176 i (by omega))
      have undoCall := keep a (saved_byte_outside_call entry callSP kf jf)
      rw [beforeMem] at undoCall
      have undoCapacity : (capacityMemory s).read a = s.mem.read a := by
        change (s.mem.writeN (s.regs.rsp + 176) 128 4).read a = _
        rw [sp]
        exact writeN_outside s.mem _ a 128 4 (fun i hi => away 176 i (by omega))
      have undoSender : (senderMemory s).read a = (capacityMemory s).read a := by
        change ((capacityMemory s).writeN (s.regs.rsp + 32) (s.regs.rsp + 48) 8).read a = _
        rw [sp]
        exact writeN_outside (capacityMemory s) _ a _ 8 (fun i hi => away 32 i (by omega))
      have undoLength : (lengthMemory s).read a = (senderMemory s).read a := by
        change ((senderMemory s).writeN (s.regs.rsp + 40) (s.regs.rsp + 176) 8).read a = _
        rw [sp]
        exact writeN_outside (senderMemory s) _ a _ 8 (fun i hi => away 40 i (by omega))
      exact received.trans (undoCall.trans (undoLength.trans (undoSender.trans undoCapacity)))
    · intro i same
      change a = call.regs.rsp + 8#64 + BitVec.ofNat 64 i.val at same
      rw [callSP, BitVec.sub_add_cancel] at same
      exact away 0 i.val (by have := i.isLt; omega) (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same)
  exact ⟨_, setup.append apiStep, args, by simp [steps], running, link, retSP, result, retFrame, retSaved,
    r12.trans eventPtr⟩

end Discv5.ShellReceive.X86_64.Windows
