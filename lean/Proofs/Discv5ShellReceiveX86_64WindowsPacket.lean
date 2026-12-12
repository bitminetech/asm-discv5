import Proofs.Discv5ShellReceiveX86_64WindowsFetch
import Proofs.Discv5ShellReceiveWindowsWords

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellReceive.WindowsWait (roundedPacket)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

set_option linter.unusedSimpArgs false

private def addHeader : Instr := ⟨.lea .q .rax {base := some .r14, disp := 63}, 4⟩
private def roundHeader : Instr := ⟨.bin .and .q (.reg .rax) (.imm (-8)), 4⟩

theorem packetSizeDecode :
    ((chunks.drop 51).take 2).map decode = [addHeader, roundHeader].map some := by
  decide +kernel

def calculatePacketSize (s : Cpu) : Cpu := step roundHeader (step addHeader s)

theorem calculate_packet_size (s : Cpu) (live : s.ms = none) :
    (calculatePacketSize s).regs.rax = roundedPacket s.regs.r14 := by
  have full (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  simp [calculatePacketSize, addHeader, roundHeader, roundedPacket, step, wellFormed2,
    Operand.isMem, Cpu.stopped, live, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask, full]

def writePacketLength : Instr := ⟨.mov .q (.mem {base := some .r12, disp := 48}) (.reg .r14), 5⟩
def writeEventSize : Instr := ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩
def writeDatagramKind : Instr := ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm 1), 9⟩
def addressPayloadEnd : Instr := ⟨.lea .q .rdi {base := some .r12, index := some .r14, disp := 56}, 5⟩
def addressEventEnd : Instr := ⟨.lea .q .rcx {base := some .r12, index := some .rax}, 4⟩
def calculatePadding : Instr := ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩
def clearPaddingByte : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def packetInstructions : List Instr :=
  [writePacketLength, addHeader, roundHeader, writeEventSize, writeDatagramKind,
    addressPayloadEnd, addressEventEnd, calculatePadding, clearPaddingByte]

def packetState (u : Cpu) : Nat → Cpu
  | 0 => u
  | n + 1 => step packetInstructions[n]! (packetState u n)


def packetOffsets : List Nat := (packetInstructions.map Instr.len).scanl Nat.add 0

theorem packetDecode :
    ((chunks.drop 50).take 9).map decode = packetInstructions.map some := by
  decide +kernel

def nativePaddingCount (length : Val) : Val := roundedPacket length - (length + 56)

def packetMemory (m : Mem) (out length : Val) : Mem :=
  ((m.writeSize .q (out + 48) length).writeSize .q out (roundedPacket length)).writeSize .q (out + 8) 1

private theorem cancel_packet_base (a b c : Val) : a+b-(a+c) = b-c := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc
    a + b + (-a + -c) = (a + -a) + (b + -c) := by ac_rfl
    _ = b + -c := by rw [BitVec.add_comm a (-a), BitVec.add_left_neg, BitVec.zero_add]

theorem packet_layout (u : Cpu) (live : u.ms = none) :
    ∀ n (_fit : n ≤ 9),
      let v := packetState u n
      let out := u.regs.r12
      let length := u.regs.r14
      let lenMemory := u.mem.writeSize .q (out + 48) length
      let sizeMemory := lenMemory.writeSize .q out (roundedPacket length)
      v.rip = u.rip + BitVec.ofNat 64 (packetOffsets[n]!) ∧ v.ms = none ∧
      v.mem = (if n = 0 then u.mem else if n < 4 then lenMemory
        else if n < 5 then sizeMemory else packetMemory u.mem out length) ∧
      v.regs = {u.regs with
        rax := if n = 9 then 0 else if n ≤ 1 then u.regs.rax else if n = 2 then length + 63 else roundedPacket length
        rdi := if 6 ≤ n then out + (length + 56) else u.regs.rdi
        rcx := if n < 7 then u.regs.rcx else if n = 7 then out + roundedPacket length else nativePaddingCount length} ∧
      v.flags.df = u.flags.df := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [packetState, packetOffsets, live]
  | succ n ih =>
    intro fit
    obtain ⟨op, ol, om, og, oflag⟩ := ih (by omega)
    have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [packetState, packetInstructions, writePacketLength, addHeader, roundHeader, writeEventSize,
        writeDatagramKind, addressPayloadEnd, addressEventEnd, calculatePadding, clearPaddingByte,
        step, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
        Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Regs.get, Regs.set,
        Value.writeView, Value.trunc, Ea.addr, Ea.offset, live, packetOffsets, BitVec.add_assoc,
        Flags.logic, Flags.sub, Flags.subResult, Flags.fromResult, roundedPacket, packetMemory, nativePaddingCount,
        op, ol, om, og, oflag, Size.mask, full, Scale.toVal, cancel_packet_base]

theorem event_contains {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (offset width : Nat)
    (fits : offset + width ≤ eventCapacity) {i : Nat} (inside : i < width) :
    (event owner).Contains ((event owner).base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply Discv5.Bucket.X86_64.offset_in (entry.regionsValid _ (by simp [ownerWrites]))
  change offset + i < eventCapacity
  omega

private theorem event_write_frame {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (offset : Nat)
    (fits : offset + 8 ≤ eventCapacity) (m : Mem) (value a : Val)
    (outside : ∀ r ∈ ownerWrites owner, ¬r.Contains a) :
    (m.writeSize .q ((event owner).base + BitVec.ofNat 64 offset) value).read a = m.read a := by
  apply Discv5.Bucket.X86_64.writeN_outside
  intro i inside equal
  exact outside (event owner) (by simp [ownerWrites])
    (equal ▸ event_contains entry offset 8 fits inside)

theorem packet_frame {g api table socket deadline owner u}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner u)
    (live : u.ms = none) (output : u.regs.r12 = owner.regs.rdx) (n : Nat) (fits : n ≤ 9) :
    Frame owner (packetState u n) := by
  intro a outside
  obtain ⟨_, _, memory, _, _⟩ := packet_layout u live n fits
  change (packetState u n).mem = _ at memory
  rw [memory, output]
  let ptr := (event owner).base
  let len := u.regs.r14
  let lenMem := u.mem.writeSize .q (ptr + 48) len
  let sizeMem := lenMem.writeSize .q ptr (roundedPacket len)
  have lenStable : lenMem.read a = u.mem.read a :=
    event_write_frame entry 48 (by decide) u.mem len a outside
  have sizeStable : sizeMem.read a = lenMem.read a := by
    simpa [sizeMem, ptr] using event_write_frame entry 0 (by decide) lenMem (roundedPacket len) a outside
  have kindStable := event_write_frame entry 8 (by decide) sizeMem 1 a outside
  by_cases zero : n = 0
  · simpa [zero] using stable a outside
  · rw [if_neg zero]
    by_cases beforeSize : n < 4
    · rw [if_pos beforeSize]
      exact lenStable.trans (stable a outside)
    · rw [if_neg beforeSize]
      by_cases beforeKind : n < 5
      · rw [if_pos beforeKind]
        exact sizeStable.trans (lenStable.trans (stable a outside))
      · rw [if_neg beforeKind]
        exact kindStable.trans (sizeStable.trans (lenStable.trans (stable a outside)))

private theorem packet_loan {g api table socket deadline owner u}
    (entry : Entry g api table socket deadline owner) (live : u.ms = none)
    (output : u.regs.r12 = owner.regs.rdx) (n : Nat) (fits : n < 9) :
    AccessLoan g owner (packetState u n) packetInstructions[n]! := by
  obtain ⟨_, _, _, registers, _⟩ := packet_layout u live n (by omega)
  have pointer : (packetState u n).regs.r12 = (event owner).base := by
    change (packetState u n).regs = _ at registers
    rw [registers]
    exact output
  have write (offset : Nat) (bound : offset + 8 ≤ eventCapacity) :
      Writes g owner ((event owner).base + BitVec.ofNat 64 offset) 8 := by
    have mem : event owner ∈ ownerWrites owner := by simp [ownerWrites]
    exact ⟨fun i inside => ⟨event owner, mem, event_contains entry offset 8 bound inside⟩,
      fun i inside => entry.writes _ mem _ (event_contains entry offset 8 bound inside)⟩
  have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [AccessLoan, observe, Discv5.ShellReceive.X86_64.Linux.observe, packetInstructions,
      writePacketLength, addHeader, roundHeader, writeEventSize, writeDatagramKind,
      addressPayloadEnd, addressEventEnd, calculatePadding, clearPaddingByte, Ea.addr, Ea.offset,
      Regs.get, Size.bytes, pointer]
  · exact write 48 (by decide)
  · simpa using write 0 (by decide)
  · exact write 8 (by decide)

private theorem packet_site (n : Fin 9) :
    let slot : Fin chunks.length := ⟨50 + n.val, by change 50 + n.val < 82; have fit := n.isLt; omega⟩
    (∀ base, (Site.wrapper slot).pc base = base + 0xd3 + BitVec.ofNat 64 (packetOffsets[n.val]!)) ∧
      decode (Site.wrapper slot).encoding = some packetInstructions[n.val]! := by
  intro slot
  have casesN : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 ∨
      n.val = 5 ∨ n.val = 6 ∨ n.val = 7 ∨ n.val = 8 := by have fit := n.isLt; omega
  obtain ⟨n, fit⟩ := n
  rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨fun base => by rw [BitVec.add_assoc]; rfl, rfl⟩

def packetTrace (u : Cpu) (n : Nat) : List Trace :=
  (List.range n).map (fun k => .nativeInstruction (observe (packetState u k) packetInstructions[k]!))

theorem packet_setup {g api table socket deadline owner u}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner u)
    (live : u.ms = none) (output : u.regs.r12 = owner.regs.rdx) (pc : u.rip = owner.rip + 0xd3)
    (n : Nat) (fits : n ≤ 9) :
    Replay g api owner socket u none (packetTrace u n) [] (packetState u n) none := by
  induction n with
  | zero => exact .done _ _
  | succ n ih =>
    have nfit : n < 9 := by omega
    obtain ⟨here, running, _, _, _⟩ := packet_layout u live n (by omega)
    change (packetState u n).rip = _ at here
    rw [pc] at here
    let i : Fin 9 := ⟨n, nfit⟩
    let slot : Fin chunks.length := ⟨50 + n, by change 50 + n < 82; omega⟩
    have shape := packet_site i
    change (∀ base, (Site.wrapper slot).pc base = base + 0xd3 + BitVec.ofNat 64 (packetOffsets[n]!)) ∧
      decode (Site.wrapper slot).encoding = some packetInstructions[n]! at shape
    have region : (⟨owner.rip, body.length⟩ : Region) ∈ linkedCode owner := by
      simp [linkedCode, codeRegions]
    have loaded := stable_loaded entry (packet_frame entry stable live output n (by omega))
      region entry.wrapper
    have run := retire_wrapper (error := none) entry loaded slot running (here.trans (shape.1 owner.rip).symm)
      shape.2 (packet_loan entry live output n nfit)
    have next : step packetInstructions[n]! (packetState u n) = packetState u (n + 1) := rfl
    rw [next] at run
    simpa [packetTrace, List.range_succ] using (ih (by omega)).append run

end Discv5.ShellReceive.X86_64.Windows
