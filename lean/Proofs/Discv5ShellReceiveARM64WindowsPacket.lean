import Proofs.Discv5ShellReceiveARM64WindowsMemory
import Proofs.Discv5ActionARM64Scalar
import Proofs.Discv5ShellReceiveWindowsWords

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (observe)
open Discv5.ShellNow.ARM64.System (Loaded)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open Discv5.ShellReceive.WindowsWait (roundedPacket)

private abbrev r : BitVec 5 → Reg := .gpr

private def addHeader : Instr := .addSubImm .W64 .ADD (r 9) (r 22) 63 false
private def roundHeader : Instr := .logicalImm .W64 .AND (r 9) (r 9) 0xfffffffffffffff8

theorem packetSizeDecode :
    ((words.drop 46).take 2).map decode = [addHeader, roundHeader].map some := by
  decide +kernel

def calculatePacketSize (base : Address) (s : State) : State :=
  let p := program base
  p.evalInst roundHeader (p.evalInst addHeader s)

theorem calculate_packet_size (base : Address) (s : State) :
    (calculatePacketSize base s).readReg64 (r 9) = roundedPacket (s.readReg64 (r 22)) := by
  simp [calculatePacketSize, addHeader, roundHeader, roundedPacket, Program.evalInst,
    execInstWithSvc, execAddSubImm, execLogicalImm, evalAddSub, evalLogical, AddWithCarry64,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    RegFile.read, RegFile.write, State.advancePC]
  bv_decide

theorem loaded_wrapper {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s) :
    Loaded words owner.pc s.mem := by
  apply stable_loaded entry stable _ entry.wrapper
  change (⟨owner.pc, body.length⟩ : Region) ∈ linkedCode owner
  simp [linkedCode, codeRegions]

def writePacketWord (s : State) (offset : Address) (src : BitVec 5) : State :=
  (s.setMem (s.mem.write64 (s.readReg64 (r 21) + offset) (s.readReg64 (r src)))).advancePC

theorem packet_store {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (running : s.status = .Running) (output : s.readReg64 (r 21) = (event owner).base)
    (slot : Slot) (pc : s.pc = pcAt owner.pc slot) (offset : Nat) (fits : offset + 8 ≤ eventCapacity)
    (src : BitVec 5) (decoded : decode words[slot.val] =
      some (.str .X64 (r src) (.Offset (r 21) (BitVec.ofNat 64 offset)))) :
    let out := writePacketWord s (BitVec.ofNat 64 offset) src
    ∃ trace, Replay api owner socket s none trace [] out none ∧ trace.length = 1 ∧ Frame owner out := by
  have grant := event_writes entry stable offset 8 fits
  rw [← output] at grant
  have run := retire_wrapper (error := none) entry (loaded_wrapper entry stable) slot running pc decoded
    (by
      constructor
      · simp [observe]
      · intro p n addressed
        change some (s.readReg64 (r 21) + BitVec.ofNat 64 offset, 8) = some (p, n) at addressed
        rw [Option.some.injEq, Prod.mk.injEq] at addressed
        obtain ⟨rfl, rfl⟩ := addressed
        exact grant)
  have effect : (program owner.pc).evalInst (.str .X64 (r src) (.Offset (r 21) (BitVec.ofNat 64 offset))) s =
      writePacketWord s (BitVec.ofNat 64 offset) src :=
    Discv5.Action.ARM64.store_gpr owner.pc s src 21 _ grant.2
  rw [effect] at run
  exact ⟨_, run, rfl, frame_same_memory rfl (frame_write64 stable _ _ grant.1)⟩

theorem arithmetic_step {api table socket deadline owner s t}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (running : s.status = .Running) (slot : Slot) (pc : s.pc = pcAt owner.pc slot)
    {instr : Instr} (decoded : decode words[slot.val] = some instr)
    (loan : AccessLoan owner s instr) (computed : (program owner.pc).evalInst instr s = t) :
    ∃ trace, Replay api owner socket s none trace [] t none ∧ trace.length = 1 := by
  have run := retire_wrapper (error := none) entry (loaded_wrapper entry stable) slot running pc decoded loan
  rw [computed] at run
  exact ⟨_, run, rfl⟩

def packetLength (s : State) : State := writePacketWord s 48 22
def packetHeaderInput (s : State) : State :=
  ((packetLength s).writeReg64 (r 9) (s.readReg64 (r 22) + 63)).advancePC
def packetRounded (s : State) : State :=
  ((packetHeaderInput s).writeReg64 (r 9) (roundedPacket (s.readReg64 (r 22)))).advancePC
def packetSized (s : State) : State := writePacketWord (packetRounded s) 0 9
def packetKindValue (s : State) : State := ((packetSized s).writeReg64 (r 10) 1).advancePC
def packetTagged (s : State) : State := writePacketWord (packetKindValue s) 8 10
def packetPayloadBase (s : State) : State :=
  ((packetTagged s).writeReg64 (r 10) (s.readReg64 (r 21) + 56)).advancePC
def packetPayloadEnd (s : State) : State :=
  ((packetPayloadBase s).writeReg64 (r 10) (s.readReg64 (r 21) + 56 + s.readReg64 (r 22))).advancePC
def packetEnd (s : State) : State :=
  ((packetPayloadEnd s).writeReg64 (r 11) (s.readReg64 (r 21) + roundedPacket (s.readReg64 (r 22)))).advancePC

theorem packet_header {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (running : s.status = .Running) (output : s.readReg64 (r 21) = (event owner).base)
    (pc : s.pc = pcAt owner.pc ⟨45, by decide⟩) :
    ∃ trace, Replay api owner socket s none trace [] (packetEnd s) none ∧
      trace.length = 9 ∧ Frame owner (packetEnd s) ∧ (packetEnd s).pc = pcAt owner.pc ⟨54, by decide⟩ := by
  obtain ⟨a, ra, ha, fa⟩ := packet_store entry stable running output ⟨45, by decide⟩ pc 48 (by decide) 22 (by decide +kernel)
  have p46 : (packetLength s).pc = pcAt owner.pc ⟨46, by decide⟩ := by
    change (s).pc + 4#64 = _
    rw [pc]
    simp [pcAt, BitVec.add_assoc]
  have e46 : (program owner.pc).evalInst (addHeader) (packetLength s) = packetHeaderInput s :=
    Discv5.Bucket.ARM64.add_imm owner.pc (packetLength s) (r 9) (r 22) 63
  obtain ⟨b, rb, hb⟩ := arithmetic_step entry fa running ⟨46, by decide⟩ p46 (by decide +kernel)
    (by simp [AccessLoan, observe, addHeader, roundHeader]) e46
  have fb : Frame owner (packetHeaderInput s) := frame_same_memory rfl fa
  have p47 : (packetHeaderInput s).pc = pcAt owner.pc ⟨47, by decide⟩ := by
    change (packetLength s).pc + 4#64 = _
    rw [p46]
    simp [pcAt, BitVec.add_assoc]
  have e47 : (program owner.pc).evalInst (roundHeader) (packetHeaderInput s) = packetRounded s :=
    rfl
  obtain ⟨c, rc, hc⟩ := arithmetic_step entry fb running ⟨47, by decide⟩ p47 (by decide +kernel)
    (by simp [AccessLoan, observe, addHeader, roundHeader]) e47
  have fc : Frame owner (packetRounded s) := frame_same_memory rfl fb
  have p48 : (packetRounded s).pc = pcAt owner.pc ⟨48, by decide⟩ := by
    change (packetHeaderInput s).pc + 4#64 = _
    rw [p47]
    simp [pcAt, BitVec.add_assoc]
  have out48 : (packetRounded s).readReg64 (r 21) = (event owner).base := output
  obtain ⟨d, rd, hd, fd⟩ := packet_store entry fc running out48 ⟨48, by decide⟩ p48 0 (by decide) 9
    (by decide +kernel)
  have p49 : (packetSized s).pc = pcAt owner.pc ⟨49, by decide⟩ := by
    change (packetRounded s).pc + 4#64 = _
    rw [p48]
    simp [pcAt, BitVec.add_assoc]
  have e49 : (program owner.pc).evalInst (.moveWide .W64 .MOVZ (r 10) 1 0) (packetSized s) = packetKindValue s :=
    rfl
  obtain ⟨e, re, he⟩ := arithmetic_step entry fd running ⟨49, by decide⟩ p49 (by decide +kernel)
    (by simp [AccessLoan, observe, addHeader, roundHeader]) e49
  have fe : Frame owner (packetKindValue s) := frame_same_memory rfl fd
  have p50 : (packetKindValue s).pc = pcAt owner.pc ⟨50, by decide⟩ := by
    change (packetSized s).pc + 4#64 = _
    rw [p49]
    simp [pcAt, BitVec.add_assoc]
  have out50 : (packetKindValue s).readReg64 (r 21) = (event owner).base := output
  obtain ⟨f, rf, hf, ff⟩ := packet_store entry fe running out50 ⟨50, by decide⟩ p50 8 (by decide) 10
    (by decide +kernel)
  have p51 : (packetTagged s).pc = pcAt owner.pc ⟨51, by decide⟩ := by
    change (packetKindValue s).pc + 4#64 = _
    rw [p50]
    simp [pcAt, BitVec.add_assoc]
  have e51 : (program owner.pc).evalInst (.addSubImm .W64 .ADD (r 10) (r 21) 56 false) (packetTagged s) = packetPayloadBase s :=
    Discv5.Bucket.ARM64.add_imm owner.pc (packetTagged s) (r 10) (r 21) 56
  obtain ⟨g, rg, hg⟩ := arithmetic_step entry ff running ⟨51, by decide⟩ p51 (by decide +kernel)
    (by simp [AccessLoan, observe, addHeader, roundHeader]) e51
  have fg : Frame owner (packetPayloadBase s) := frame_same_memory rfl ff
  have p52 : (packetPayloadBase s).pc = pcAt owner.pc ⟨52, by decide⟩ := by
    change (packetTagged s).pc + 4#64 = _
    rw [p51]
    simp [pcAt, BitVec.add_assoc]
  have e52 : (program owner.pc).evalInst (.addSubShift .W64 .ADD (r 10) (r 10) (r 22) .LSL 0) (packetPayloadBase s) = packetPayloadEnd s :=
    Discv5.Action.ARM64.add_gpr owner.pc (packetPayloadBase s) (r 10) (r 10) (r 22)
  obtain ⟨h, rh, hh⟩ := arithmetic_step entry fg running ⟨52, by decide⟩ p52 (by decide +kernel)
    (by simp [AccessLoan, observe, addHeader, roundHeader]) e52
  have fh : Frame owner (packetPayloadEnd s) := frame_same_memory rfl fg
  have p53 : (packetPayloadEnd s).pc = pcAt owner.pc ⟨53, by decide⟩ := by
    change (packetPayloadBase s).pc + 4#64 = _
    rw [p52]
    simp [pcAt, BitVec.add_assoc]
  have e53 : (program owner.pc).evalInst (.addSubShift .W64 .ADD (r 11) (r 21) (r 9) .LSL 0) (packetPayloadEnd s) = packetEnd s :=
    Discv5.Action.ARM64.add_gpr owner.pc (packetPayloadEnd s) (r 11) (r 21) (r 9)
  obtain ⟨i, ri, hi⟩ := arithmetic_step entry fh running ⟨53, by decide⟩ p53 (by decide +kernel)
    (by simp [AccessLoan, observe, addHeader, roundHeader]) e53
  have fi : Frame owner (packetEnd s) := frame_same_memory rfl fh
  have p54 : (packetEnd s).pc = pcAt owner.pc ⟨54, by decide⟩ := by
    change (packetPayloadEnd s).pc + 4#64 = _
    rw [p53]
    simp [pcAt, BitVec.add_assoc]
  exact ⟨_, ((((((((ra.append rb).append rc).append rd).append re).append rf).append rg).append rh).append ri),
    by simp only [List.length_append, ha, hb, hc, hd, he, hf, hg, hh, hi], fi, p54⟩

end Discv5.ShellReceive.ARM64.Windows
