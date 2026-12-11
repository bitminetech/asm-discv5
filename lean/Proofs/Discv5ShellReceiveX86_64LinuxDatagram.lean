import Proofs.Discv5ShellReceiveX86_64LinuxEvent

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def writePacketLength : Instr := ⟨.mov .q (.mem {base := some .r12, disp := 48}) (.reg .r14), 5⟩
def roundingInput : Instr := ⟨.lea .q .rax {base := some .r14, disp := 63}, 4⟩
def roundEvent : Instr := ⟨.bin .and .q (.reg .rax) (.imm (-8)), 4⟩
def writeEventSize : Instr := ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩
def writeDatagramKind : Instr := ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm 1), 9⟩
def addressPayloadEnd : Instr := ⟨.lea .q .rdi {base := some .r12, index := some .r14, disp := 56}, 5⟩
def addressEventEnd : Instr := ⟨.lea .q .rcx {base := some .r12, index := some .rax}, 4⟩
def calculatePadding : Instr := ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩
def clearPaddingByte : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def packetInstructions : List Instr :=
  [writePacketLength, roundingInput, roundEvent, writeEventSize, writeDatagramKind,
    addressPayloadEnd, addressEventEnd, calculatePadding, clearPaddingByte]

def packetState (u : Cpu) : Nat → Cpu
  | 0 => u
  | n + 1 => step packetInstructions[n]! (packetState u n)

def packetTrace (u : Cpu) (n : Nat) : List Observation :=
  (List.range n).map fun k => .user (observe (packetState u k) packetInstructions[k]!)

def rounded (length : Val) : Val := (length + 63) &&& (-8)
def nativePaddingCount (length : Val) : Val := rounded length - (length + 56)

def packetMemory (m : Mem) (out length : Val) : Mem :=
  ((m.writeSize .q (out + 48) length).writeSize .q out (rounded length)).writeSize .q (out + 8) 1

private theorem cancel_packet_base (a b c : Val) : a+b-(a+c) = b-c := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc
    a + b + (-a + -c) = (a + -a) + (b + -c) := by ac_rfl
    _ = b + -c := by rw [BitVec.add_comm a (-a), BitVec.add_left_neg, BitVec.zero_add]

theorem packet_layout {s u : Cpu} (pc : u.rip = pcAt s.rip ⟨64, by decide⟩)
    (live : u.ms = none) :
    ∀ n (fit : n ≤ 9),
      let v := packetState u n
      let out := u.regs.r12
      let length := u.regs.r14
      let lenMemory := u.mem.writeSize .q (out + 48) length
      let sizeMemory := lenMemory.writeSize .q out (rounded length)
      v.rip = pcAt s.rip ⟨64+n, by change 64+n < 89; omega⟩ ∧ v.ms = none ∧
      v.mem = (if n = 0 then u.mem else if n < 4 then lenMemory
        else if n < 5 then sizeMemory else packetMemory u.mem out length) ∧
      v.regs = {u.regs with
        rax := if n = 9 then 0 else if n ≤ 1 then u.regs.rax else if n = 2 then length + 63 else rounded length
        rdi := if 6 ≤ n then out + (length + 56) else u.regs.rdi
        rcx := if n < 7 then u.regs.rcx else if n = 7 then out + rounded length else nativePaddingCount length} ∧
      v.flags.df = u.flags.df := by
  intro n
  induction n with
  | zero =>
    intro _
    simpa [packetState, live] using pc
  | succ n ih =>
    intro fit
    obtain ⟨op, ol, om, og, oflag⟩ := ih (by omega)
    have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [packetState, packetInstructions, writePacketLength, roundingInput, roundEvent, writeEventSize,
        writeDatagramKind, addressPayloadEnd, addressEventEnd, calculatePadding, clearPaddingByte,
        step, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
        Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Regs.get, Regs.set,
        Value.writeView, Value.trunc, Ea.addr, Ea.offset, live, pc, pcAt, offsets, BitVec.add_assoc,
        Flags.logic, Flags.sub, Flags.subResult, Flags.fromResult, rounded, packetMemory, nativePaddingCount,
        op, ol, om, og, oflag, Size.mask, full, Scale.toVal, cancel_packet_base]

theorem packet_setup_instruction (n : Nat) (fit : n < 9) :
    instruction ⟨64+n, by change 64+n < 89; omega⟩ = .user packetInstructions[n]! := by
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem packet_setup_frame {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨64, by decide⟩) (live : u.ms = none) (stable : Frame s u)
    (output : u.regs.r12 = s.regs.rdx) (n : Nat) (fit : n ≤ 9) :
    Frame s (packetState u n) := by
  intro a outside
  obtain ⟨_, _, mem, _, _⟩ := packet_layout pc live n fit
  change (packetState u n).mem = _ at mem
  rw [mem, output]
  have wl := event_store_frame e 48 (by decide) u.regs.r14 u.mem a outside
  have ws := event_store_frame e 0 (by decide) (rounded u.regs.r14)
    (u.mem.writeSize .q (s.regs.rdx + 48) u.regs.r14) a outside
  change ((u.mem.writeSize .q (s.regs.rdx + 48) u.regs.r14).writeSize .q (s.regs.rdx+0#64)
    (rounded u.regs.r14)).read a = (u.mem.writeSize .q (s.regs.rdx + 48) u.regs.r14).read a at ws
  rw [BitVec.add_zero] at ws
  have wk := event_store_frame e 8 (by decide) 1
    ((u.mem.writeSize .q (s.regs.rdx+48) u.regs.r14).writeSize .q s.regs.rdx (rounded u.regs.r14)) a outside
  by_cases zero : n = 0
  · simpa [zero] using stable a outside
  · rw [if_neg zero]
    by_cases beforeSize : n < 4
    · rw [if_pos beforeSize]
      exact wl.trans (stable a outside)
    · rw [if_neg beforeSize]
      by_cases beforeKind : n < 5
      · rw [if_pos beforeKind]
        exact ws.trans (wl.trans (stable a outside))
      · rw [if_neg beforeKind]
        exact wk.trans (ws.trans (wl.trans (stable a outside)))

theorem packet_header_setup {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨64, by decide⟩) (live : u.ms = none) (stable : Frame s u)
    (output : u.regs.r12 = s.regs.rdx) (n : Nat) (fit : n ≤ 9) :
    Replay s.rip (continuation s) s.regs.rsp u (packetTrace u n) [] (packetState u n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    obtain ⟨ip, il, _, _, _⟩ := packet_layout pc live n (by omega)
    have run := ordinary_step e ⟨64+n, by change 64+n < 89; omega⟩ packetInstructions[n]!
      (packet_setup_instruction n (by omega)) il (packet_setup_frame e pc live stable output n (by omega)) ip
      (rfl : step packetInstructions[n]! (packetState u n) = packetState u (n+1))
    simpa [packetTrace, List.range_succ, packetState] using (ih (by omega)).append run

theorem rounded_ge_payload (length : Val) (fit : length ≤ 1280) :
    length + 56 ≤ rounded length :=
  (event_words length fit).1

theorem native_padding_natural (length : Val) (fit : length ≤ 1280) :
    nativePaddingCount length = (8 - length % 8) % 8 :=
  (event_words length fit).2.2.2

theorem packet_pad_access {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨64, by decide⟩) (live : u.ms = none)
    (output : u.regs.r12 = s.regs.rdx) (payloadFits : u.regs.r14 ≤ 1280) :
    let p := packetState u 9
    PaddingRegion s p (nativePaddingCount u.regs.r14).toNat := by
  obtain ⟨_, _, _, regs, _⟩ := packet_layout pc live 9 (by decide)
  have lp : u.regs.r14.toNat ≤ 1280 := payloadFits
  have endBound : (rounded u.regs.r14).toNat ≤ 1336 := (event_words _ payloadFits).2.1
  have sum : (u.regs.r14 + 56).toNat = u.regs.r14.toNat + 56 := by
    rw [BitVec.toNat_add]
    change (u.regs.r14.toNat + 56) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have pd : (nativePaddingCount u.regs.r14).toNat =
      (rounded u.regs.r14).toNat - (u.regs.r14.toNat + 56) := by
    unfold nativePaddingCount
    rw [BitVec.toNat_sub_of_le (rounded_ge_payload _ payloadFits), sum]
  dsimp only
  unfold PaddingRegion
  intro j fit
  have whereByte : (packetState u 9).regs.rdi + BitVec.ofNat 64 j =
      s.regs.rdx + BitVec.ofNat 64 (u.regs.r14.toNat + 56 + j) := by
    change (packetState u 9).regs.rdi + BitVec.ofNat 64 j = _
    rw [regs]
    change u.regs.r12 + (u.regs.r14 + 56#64) + BitVec.ofNat 64 j = _
    rw [output, BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_add]
    simp [BitVec.ofNat_toNat]
  rw [whereByte]
  apply Or.inr
  apply event_byte e
  rw [pd] at fit
  change u.regs.r14.toNat + 56 + j < 1336
  omega

def packetToReturn : Instr := ⟨.jmp (.rel 28), 2⟩

theorem zeros_outside (m : Mem) (start a : Val) (n : Nat)
    (outside : ∀ i < n, a ≠ start + BitVec.ofNat 64 i) :
    (zeroBytes m start n).read a = m.read a := by
  induction n generalizing m start with
  | zero => rfl
  | succ n ih =>
    have atFirst : a ≠ start := by simpa using outside 0 (by omega)
    unfold zeroBytes
    rw [ih, Mem.read_write_ne _ _ _ _ atFirst]
    intro i fit
    rw [BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    exact outside (1+i) (by omega)

theorem packet_setup_within {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨64, by decide⟩) (live : u.ms = none)
    (output : u.regs.r12 = s.regs.rdx) {n : Nat} (fit : n ≤ 9) :
    TraceWithin s (packetTrace u n) := by
  intro obs listed
  obtain ⟨k, member, rfl⟩ := List.mem_map.mp listed
  have small : k < 9 := by have small := List.mem_range.mp member; omega
  obtain ⟨site, _, _, regs, _⟩ := packet_layout pc live k (by omega)
  have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨parent_fetch_within (slot := ⟨64, by decide⟩) (length := 5) e site (by decide), AccessWithin.writeOnly rfl ?_ (event_writes_span e 48 8 (by decide))⟩
    simp [observe, packetInstructions, writePacketLength, Ea.addr, Ea.offset, Regs.get, Size.bytes, regs, output]
  · exact ⟨parent_fetch_within (slot := ⟨65, by decide⟩) (length := 4) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (slot := ⟨66, by decide⟩) (length := 4) e site (by decide), AccessWithin.noData rfl rfl⟩
  · refine ⟨parent_fetch_within (slot := ⟨67, by decide⟩) (length := 4) e site (by decide), AccessWithin.writeOnly rfl ?_ (event_writes_span e 0 8 (by decide))⟩
    simp [observe, packetInstructions, writeEventSize, Ea.addr, Ea.offset, Regs.get, Size.bytes, regs, output]
  · refine ⟨parent_fetch_within (slot := ⟨68, by decide⟩) (length := 9) e site (by decide), AccessWithin.writeOnly rfl ?_ (event_writes_span e 8 8 (by decide))⟩
    simp [observe, packetInstructions, writeDatagramKind, Ea.addr, Ea.offset, Regs.get, Size.bytes, regs, output]
  · exact ⟨parent_fetch_within (slot := ⟨69, by decide⟩) (length := 5) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (slot := ⟨70, by decide⟩) (length := 4) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (slot := ⟨71, by decide⟩) (length := 3) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (slot := ⟨72, by decide⟩) (length := 2) e site (by decide), AccessWithin.noData rfl rfl⟩

theorem finish_packet_event {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨64, by decide⟩) (live : u.ms = none) (stable : Frame s u)
    (output : u.regs.r12 = s.regs.rdx) (size : u.regs.r14 ≤ 1280)
    (forward : u.flags.df = false) :
    ∃ v trace, Replay s.rip (continuation s) s.regs.rsp u trace [] v ∧ trace.length ≤ 18 ∧
      v.rip = pcAt s.rip ⟨80, by decide⟩ ∧ v.ms = none ∧ Frame s v ∧ v.flags.df = false ∧
      v.regs.rsp = u.regs.rsp ∧
      v.mem = zeroBytes (packetMemory u.mem s.regs.rdx u.regs.r14)
        (s.regs.rdx + (u.regs.r14 + 56)) (nativePaddingCount u.regs.r14).toNat ∧ TraceWithin s trace := by
  let p := packetState u 9
  let n := (nativePaddingCount u.regs.r14).toNat
  obtain ⟨ppc, plive, pmem, pregs, pdf⟩ := packet_layout pc live 9 (by decide)
  have pFrame : Frame s p := packet_setup_frame e pc live stable output 9 (by decide)
  have rhead := packet_header_setup e pc live stable output 9 (by decide)
  have good : PaddingRegion s p n := packet_pad_access e pc live output size
  have limit : n ≤ 7 := (event_words _ size).2.2.1
  have count : p.regs.rcx = BitVec.ofNat 64 n := by
    change (packetState u 9).regs.rcx = _
    rw [pregs]
    change nativePaddingCount u.regs.r14 = BitVec.ofNat 64 (nativePaddingCount u.regs.r14).toNat
    simp
  have dir : p.flags.df = false := pdf.trans forward
  have zero : p.regs.rax = 0 := by change (packetState u 9).regs.rax = _; rw [pregs]; rfl
  obtain ⟨after, padTrace, rpad, len, exit, padWithin⟩ := pad_run e n limit plive ppc pFrame good count dir zero
  have frameAfter : Frame s after := by
    intro a outside
    rw [exit.memory, zeros_outside]
    · exact pFrame a outside
    · intro j fit hit
      exact outside (hit.symm ▸ good j fit)
  have pcAfter : after.rip = pcAt s.rip ⟨74, by decide⟩ := by
    rw [exit.pc]
    change (packetState u 9).rip + 2 = _
    rw [ppc]
    simp [pcAt, offsets, BitVec.add_assoc]
  have target : after.rip + 2#64 + 28 = pcAt s.rip ⟨80, by decide⟩ := by
    rw [pcAfter]
    simp [pcAt, offsets, BitVec.add_assoc]
  have canon : canonical (after.rip + 2#64 + 28) = true := by
    rw [target]
    exact (e.codeGrant _ (.inl (inText e.codeValid ⟨80, by decide⟩))).2
  have jumped : step packetToReturn after = {after with rip := pcAt s.rip ⟨80, by decide⟩} := by
    rw [packetToReturn, step_jmp_rel 28 (exit.live.trans plive) canon, target]
  have rjump := ordinary_step e ⟨74, by decide⟩ _ rfl (exit.live.trans plive) frameAfter pcAfter jumped
  have jumpWithin : TraceWithin s [.user (observe after packetToReturn)] :=
    .single ⟨parent_fetch_within (length := 2) e pcAfter (by decide), AccessWithin.noData rfl rfl⟩
  have headWithin := packet_setup_within e pc live output (n := 9) (by decide)
  refine ⟨_, _, (rhead.append rpad).append rjump, ?_, rfl, exit.live.trans plive, ?_, exit.df, ?_, ?_,
    (headWithin.append padWithin).append jumpWithin⟩
  · simp [packetTrace, len]
    omega
  · exact frameAfter
  · have same := exit.otherRegs .rsp (by decide) (by decide)
    change after.regs.rsp = (packetState u 9).regs.rsp at same
    rw [same, pregs]
  · change after.mem = _
    rw [exit.memory]
    change zeroBytes (packetState u 9).mem (packetState u 9).regs.rdi n = _
    rw [pmem, pregs]
    simp [output, n]

def unsupportedEndpoint : Instr := ⟨.mov .d (.reg .r13) (.imm 97), 6⟩
def endpointFailure : Instr := ⟨.jcc .e 50, 2⟩
def initializedEndpointError (u : Cpu) : Cpu := step unsupportedEndpoint u
def testedEndpointStatus (u : Cpu) : Cpu := step testPollReady (initializedEndpointError u)
def endpointResultTarget (s u : Cpu) : Cpu := {(testedEndpointStatus u) with
  rip := (if u.regs.rax = 0 then pcAt s.rip ⟨77, by decide⟩ else pcAt s.rip ⟨64, by decide⟩)}

theorem endpoint_status_route {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨61, by decide⟩) (live : u.ms = none) (stable : Frame s u) :
    let v := endpointResultTarget s u
    Replay s.rip (continuation s) s.regs.rsp u
      [.user (observe u unsupportedEndpoint), .user (observe (initializedEndpointError u) testPollReady),
        .user (observe (testedEndpointStatus u) endpointFailure)] [] v ∧
      v.mem = u.mem ∧ v.regs = {u.regs with r13 := 97} ∧ v.ms = none ∧ v.flags.df = u.flags.df ∧
      TraceWithin s [.user (observe u unsupportedEndpoint), .user (observe (initializedEndpointError u) testPollReady),
        .user (observe (testedEndpointStatus u) endpointFailure)] := by
  have a : initializedEndpointError u = {u with
      regs := {u.regs with r13 := 97}
      rip := pcAt s.rip ⟨62, by decide⟩} := by
    rw [initializedEndpointError, unsupportedEndpoint, step_mov_reg_imm .d .r13 97 live]
    simp [Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, pc, pcAt, offsets, BitVec.add_assoc]
  have full (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  have q : (testedEndpointStatus u).rip = pcAt s.rip ⟨63, by decide⟩ ∧
      (testedEndpointStatus u).ms = none ∧ (testedEndpointStatus u).mem = u.mem ∧
      (testedEndpointStatus u).regs = {u.regs with r13 := 97} ∧
      (testedEndpointStatus u).flags.df = u.flags.df ∧
      (testedEndpointStatus u).flags.zf = decide (u.regs.rax = 0) := by
    simp [testedEndpointStatus, testPollReady, a, step, wellFormed2, Operand.isMem, Cpu.stopped, live,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Regs.get, Value.trunc, Size.mask,
      full, Flags.logic, Flags.fromResult, Value.isZero, Bool.beq_eq_decide_eq, pcAt, offsets, BitVec.add_assoc]
  obtain ⟨bp, bl, bm, bg, bf, bz⟩ := q
  have ra : Replay s.rip (continuation s) s.regs.rsp u [.user (observe u unsupportedEndpoint)] [] (initializedEndpointError u) :=
    ordinary_step e ⟨61, by decide⟩ _ rfl live stable pc rfl
  have rb : Replay s.rip (continuation s) s.regs.rsp (initializedEndpointError u)
      [.user (observe (initializedEndpointError u) testPollReady)] [] (testedEndpointStatus u) :=
    ordinary_step e ⟨62, by decide⟩ _ rfl (by simpa [a]) (by simpa [Frame, a] using stable) (by rw [a]) rfl
  have rawC := conditional_step e (u := testedEndpointStatus u) ⟨63, by decide⟩ ⟨77, by decide⟩
    ⟨64, by decide⟩ .e 50 2 rfl (by simp [pcAt, offsets, BitVec.add_assoc])
    (by simp [pcAt, offsets, BitVec.add_assoc]) bp bl (by simpa [Frame, bm] using stable)
  have sel : Cc.e.eval (testedEndpointStatus u).flags = decide (u.regs.rax = 0) := bz
  rw [sel] at rawC
  refine ⟨by simpa [endpointResultTarget, endpointFailure] using ra.append (rb.append rawC),
    bm, bg, bl, bf, ?_⟩
  intro obs listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact ⟨parent_fetch_within (length := 6) e pc (by decide), AccessWithin.noData rfl rfl⟩
  · have site : (initializedEndpointError u).rip = pcAt s.rip ⟨62, by decide⟩ := by rw [a]
    exact ⟨parent_fetch_within (length := 3) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (length := 2) e bp (by decide), AccessWithin.noData rfl rfl⟩

end Discv5.ShellReceive.X86_64.Linux
