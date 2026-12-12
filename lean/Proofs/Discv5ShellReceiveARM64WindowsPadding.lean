import Proofs.Discv5ShellReceiveARM64WindowsPacket

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (observe)
open Discv5.Model.Closer.ARM64 (compareFlags)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private abbrev r : BitVec 5 → Reg := .gpr

private def compareEnd : Instr := .addSubShift .W64 .SUBS .xzr (r 10) (r 11) .LSL 0
private def skipPadding : Instr := .bCond .CS 68
private def zeroByte : Instr := .str .B8 .xzr (.PostIndex (r 10) 1)
private def loop : Instr := .b (-12#64)

theorem padDecode :
    ((words.drop 54).take 4).map decode = [compareEnd, skipPadding, zeroByte, loop].map some := by
  decide +kernel

def padCompared (s : State) : State :=
  (s.setPState (compareFlags (s.readReg64 (r 10)) (s.readReg64 (r 11)))).advancePC

def padTest (base : Address) (s : State) : State :=
  let next : Slot :=
    if (s.readReg64 (r 11)).toNat ≤ (s.readReg64 (r 10)).toNat then ⟨72, by decide⟩
      else ⟨56, by decide⟩
  (padCompared s).setPC (pcAt base next)

theorem pad_test {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (running : s.status = .Running) (pc : s.pc = pcAt owner.pc ⟨54, by decide⟩) :
    ∃ trace, Replay api owner socket s none trace [] (padTest owner.pc s) none ∧ trace.length = 2 := by
  have cmp : (program owner.pc).evalInst compareEnd s = padCompared s :=
    Discv5.Action.ARM64.compare_gpr owner.pc s (r 10) (r 11)
  obtain ⟨before, first, firstLen⟩ := arithmetic_step entry stable running ⟨54, by decide⟩ pc
    (by decide +kernel) (by simp [AccessLoan, observe, compareEnd]) cmp
  have thenPC : (padCompared s).pc = pcAt owner.pc ⟨55, by decide⟩ := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [pcAt, BitVec.add_assoc]
  have condition (a b : Address) :
      ConditionHolds .CS (compareFlags a b) = decide (b.toNat ≤ a.toNat) := by
    change _ = decide (b ≤ a)
    dsimp only [ConditionHolds, compareFlags, AddWithCarry64]
    bv_decide
  have jump : (program owner.pc).evalInst skipPadding (padCompared s) = padTest owner.pc s := by
    change (if ConditionHolds .CS (compareFlags (s.readReg64 (r 10)) (s.readReg64 (r 11)))
      then (padCompared s).setPC ((padCompared s).pc + 68) else (padCompared s).advancePC) = _
    rw [condition]
    by_cases done : (s.readReg64 (r 11#5)).toNat ≤ (s.readReg64 (r 10#5)).toNat
    · simp [padTest, done, thenPC, pcAt, BitVec.add_assoc]
    · have skip : (padCompared s).pc + 4#64 = pcAt owner.pc ⟨56, by decide⟩ := by
        rw [thenPC]
        simp [pcAt, BitVec.add_assoc]
      simp [padTest, done, State.advancePC, State.setPC, skip]
  obtain ⟨after, second, secondLen⟩ := arithmetic_step entry
    (frame_same_memory (t := padCompared s) rfl stable) running ⟨55, by decide⟩ thenPC
    (by decide +kernel) (by simp [AccessLoan, observe, skipPadding]) jump
  exact ⟨_, first.append second, by simp [firstLen, secondLen]⟩

def padWrite (s : State) : State :=
  let pointer := s.readReg64 (r 10)
  ((s.setMem (s.mem.write8 pointer 0)).writeReg64 (r 10) (pointer + 1)).advancePC

def padLoop (base : Address) (s : State) : State :=
  (padWrite s).setPC (pcAt base ⟨54, by decide⟩)

theorem pad_store {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (running : s.status = .Running) (pc : s.pc = pcAt owner.pc ⟨56, by decide⟩)
    (offset : Nat) (fits : offset < eventCapacity)
    (pointer : s.readReg64 (r 10) = (event owner).base + BitVec.ofNat 64 offset) :
    ∃ trace, Replay api owner socket s none trace [] (padLoop owner.pc s) none ∧
      trace.length = 2 ∧ Frame owner (padLoop owner.pc s) := by
  have grant := event_writes entry stable offset 1 (by omega)
  rw [← pointer] at grant
  have effect : (program owner.pc).evalInst zeroByte s = padWrite s := by
    change (if !(s.mem.canWrite (s.readReg64 (r 10)) 1) then _ else _) = _
    rw [grant.2]
    rfl
  have store := retire_wrapper (error := none) entry (loaded_wrapper entry stable) ⟨56, by decide⟩ running pc
    (show decode words[56] = some zeroByte by decide +kernel) (by
      constructor
      · simp [observe, zeroByte]
      · intro p n seen
        change some (s.readReg64 (r 10), 1) = some (p, n) at seen
        rw [Option.some.injEq, Prod.mk.injEq] at seen
        obtain ⟨rfl, rfl⟩ := seen
        exact grant)
  rw [effect] at store
  have nextFrame : Frame owner (padWrite s) :=
    frame_same_memory rfl (frame_write8 stable _ _ grant.1)
  have nextPC : (padWrite s).pc = pcAt owner.pc ⟨57, by decide⟩ := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [pcAt, BitVec.add_assoc]
  have backwards : (program owner.pc).evalInst loop (padWrite s) = padLoop owner.pc s := by
    change (padWrite s).setPC ((padWrite s).pc + (-12#64)) = _
    rw [nextPC]
    simp [padLoop, pcAt, BitVec.add_assoc]
  obtain ⟨trace, run, length⟩ := arithmetic_step entry nextFrame running ⟨57, by decide⟩ nextPC
    (by decide +kernel) (by simp [AccessLoan, observe, loop]) backwards
  exact ⟨_, store.append run, by simp [length], frame_same_memory rfl nextFrame⟩

def zeroBytes (m : Memory) (pointer : Address) : Nat → Memory
  | 0 => m
  | n + 1 => zeroBytes (m.write8 pointer 0) (pointer + 1) n

private theorem event_offset_nat {api table socket deadline owner}
    (entry : Entry api table socket deadline owner) (offset : Nat) (fits : offset ≤ eventCapacity) :
    ((event owner).base + BitVec.ofNat 64 offset).toNat = (event owner).base.toNat + offset := by
  have limit := entry.eventEnd
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem pad_run {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (n offset : Nat)
    (fits : offset + n ≤ eventCapacity) (stable : Frame owner s)
    (running : s.status = .Running) (pc : s.pc = pcAt owner.pc ⟨54, by decide⟩)
    (pointer : s.readReg64 (r 10) = (event owner).base + BitVec.ofNat 64 offset)
    (stop : s.readReg64 (r 11) = (event owner).base + BitVec.ofNat 64 (offset + n)) :
    ∃ out trace, Replay api owner socket s none trace [] out none ∧ trace.length = 4 * n + 2 ∧
      out.pc = pcAt owner.pc ⟨72, by decide⟩ ∧ out.sp = s.sp ∧ out.status = .Running ∧
      out.mem = zeroBytes s.mem (s.readReg64 (r 10)) n ∧ Frame owner out := by
  induction n generalizing offset s with
  | zero =>
    obtain ⟨trace, run, length⟩ := pad_test entry stable running pc
    have eq : s.readReg64 (r 11) = s.readReg64 (r 10) := by rw [stop, pointer, Nat.add_zero]
    have done : (s.readReg64 (r 11#5)).toNat ≤ (s.readReg64 (r 10#5)).toNat := by
      rw [show s.readReg64 (r 11#5) = s.readReg64 (r 10#5) from eq]
      exact Nat.le_refl _
    refine ⟨padTest owner.pc s, trace, run, length, ?_, ?_, ?_, ?_, ?_⟩
    · simp [padTest, done, State.setPC]
    · simp [padTest, padCompared, done, State.setPC, State.setPState, State.advancePC]
    · simpa [padTest, padCompared, done, State.setPC, State.setPState, State.advancePC] using running
    · simp [padTest, padCompared, done, State.setPC, State.setPState, State.advancePC, zeroBytes]
    · exact frame_same_memory (by simp [padTest, padCompared, done, State.setPC, State.setPState,
        State.advancePC]) stable
  | succ n ih =>
    have more : (s.readReg64 (r 10#5)).toNat < (s.readReg64 (r 11#5)).toNat := by
      rw [show s.readReg64 (r 10#5) = _ from pointer, show s.readReg64 (r 11#5) = _ from stop,
        event_offset_nat entry offset (by omega), event_offset_nat entry _ fits]
      omega
    let test := padTest owner.pc s
    obtain ⟨headTrace, head, headLen⟩ := pad_test entry stable running pc
    have testPC : test.pc = pcAt owner.pc ⟨56, by decide⟩ := by
      simp [test, padTest, Nat.not_le.mpr more, State.setPC]
    have testStable : Frame owner test := by
      apply frame_same_memory _ stable
      simp [test, padTest, padCompared, Nat.not_le.mpr more, State.setPC, State.setPState, State.advancePC]
    have testRunning : test.status = .Running := by
      simpa [test, padTest, padCompared, Nat.not_le.mpr more, State.setPC, State.setPState, State.advancePC]
        using running
    have testPtr : test.readReg64 (r 10) = (event owner).base + BitVec.ofNat 64 offset := by
      simpa [test, padTest, padCompared, Nat.not_le.mpr more, State.setPC, State.setPState, State.advancePC]
        using pointer
    obtain ⟨storeTrace, store, storeLen, nextFrame⟩ :=
      pad_store entry testStable testRunning testPC offset (by omega) testPtr
    let next := padLoop owner.pc test
    have nextRunning : next.status = .Running := by
      change test.status = .Running
      exact testRunning
    have nextPtr : next.readReg64 (r 10) = (event owner).base + BitVec.ofNat 64 (offset + 1) := by
      change test.readReg64 (r 10) + 1#64 = _
      rw [testPtr, BitVec.add_assoc, BitVec.ofNat_add]
    have nextStop : next.readReg64 (r 11) = (event owner).base + BitVec.ofNat 64 (offset + 1 + n) := by
      have testStop : test.readReg64 (r 11) = s.readReg64 (r 11) := by
        simp [test, padTest, padCompared, State.setPC, State.setPState,
          State.advancePC, State.readReg64]
      change test.readReg64 (r 11) = _
      rw [testStop, stop, show offset + 1 + n = offset + (n + 1) by omega]
    obtain ⟨out, tailTrace, tail, tailLen, outPC, outSP, outLive, outMem, outFrame⟩ :=
      ih (s := next) (offset + 1) (by omega) nextFrame nextRunning rfl nextPtr nextStop
    refine ⟨out, _, (head.append store).append tail, ?_, outPC, ?_, outLive, ?_, outFrame⟩
    · simp only [List.length_append, headLen, storeLen, tailLen]
      omega
    · rw [outSP]
      simp [next, test, padTest, padCompared, padLoop, padWrite, Nat.not_le.mpr more,
        State.setPC, State.setPState, State.advancePC, State.setMem, State.writeReg64, RegFile.write]
    · have testMem : test.mem = s.mem := by
        simp [test, padTest, padCompared, Nat.not_le.mpr more, State.setPC, State.setPState, State.advancePC]
      have ptrKept : test.readReg64 (r 10) = s.readReg64 (r 10) := testPtr.trans pointer.symm
      rw [outMem]
      change zeroBytes (test.mem.write8 (test.readReg64 (r 10)) 0)
        (test.readReg64 (r 10) + 1) n = _
      rw [testMem, ptrKept]
      rfl

def packetMemory (m : Memory) (output length : Address) : Memory :=
  ((m.write64 (output + 48) length).write64 output
    (Discv5.ShellReceive.WindowsWait.roundedPacket length)).write64 (output + 8) 1

/-- After endpoint acceptance the wrapper publishes the datagram fields and
zeroes its tail. No packet bytes are read during this segment. -/
theorem publish_packet {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (running : s.status = .Running) (output : s.readReg64 (r 21) = (event owner).base)
    (pc : s.pc = pcAt owner.pc ⟨45, by decide⟩)
    (size : (s.readReg64 (r 22)).toNat ≤ packetCapacity) :
    ∃ out trace, Replay api owner socket s none trace [] out none ∧ trace.length ≤ 39 ∧
      out.pc = pcAt owner.pc ⟨72, by decide⟩ ∧ out.sp = s.sp ∧ out.status = .Running ∧
      Frame owner out ∧
      out.mem = zeroBytes (packetMemory s.mem (event owner).base (s.readReg64 (r 22)))
        ((event owner).base + BitVec.ofNat 64 (56 + (s.readReg64 (r 22)).toNat))
        (tailPadding (s.readReg64 (r 22)).toNat) := by
  let length := s.readReg64 (r 22)
  let offset := 56 + length.toNat
  let n := tailPadding length.toNat
  obtain ⟨headerTrace, header, headerLen, paddedFrame, paddedPC⟩ :=
    packet_header entry stable running output pc
  have bound := Discv5.ShellReceive.WindowsWait.roundedPacket_fits length size
  have rounded := Discv5.ShellReceive.WindowsWait.roundedPacket_toNat length size
  have fits : offset + n ≤ eventCapacity := by rw [rounded] at bound; exact bound
  have start : (packetEnd s).readReg64 (r 10) = (event owner).base + BitVec.ofNat 64 offset := by
    change s.readReg64 (r 21) + 56#64 + length = _
    rw [output, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
  have finish : (packetEnd s).readReg64 (r 11) = (event owner).base + BitVec.ofNat 64 (offset + n) := by
    change s.readReg64 (r 21) + Discv5.ShellReceive.WindowsWait.roundedPacket length = _
    have word : Discv5.ShellReceive.WindowsWait.roundedPacket length = BitVec.ofNat 64 (offset + n) := by
      apply BitVec.eq_of_toNat_eq
      have representable : offset + n < 2^64 := by unfold eventCapacity at fits; omega
      rw [rounded, BitVec.toNat_ofNat, Nat.mod_eq_of_lt representable]
    rw [output, word]
  obtain ⟨out, padTrace, padding, padLen, joined, sp, alive, memory, safe⟩ :=
    pad_run entry n offset fits paddedFrame running paddedPC start finish
  refine ⟨out, _, header.append padding, ?_, joined, sp, alive, safe, ?_⟩
  · have small := tailPadding_lt length.toNat
    simp only [List.length_append, headerLen, padLen]
    change 9 + (4 * tailPadding length.toNat + 2) ≤ 39
    omega
  · have headerMemory : (packetEnd s).mem = packetMemory s.mem (event owner).base length := by
      change ((s.mem.write64 (s.readReg64 (r 21) + 48) length).write64
        (s.readReg64 (r 21) + 0#64) (Discv5.ShellReceive.WindowsWait.roundedPacket length)).write64
        (s.readReg64 (r 21) + 8) 1 = _
      rw [output, BitVec.add_zero]
      rfl
    rw [memory, start, headerMemory]

end Discv5.ShellReceive.ARM64.Windows
