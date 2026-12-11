import Proofs.Discv5ShellReceiveX86_64LinuxClock

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_word_unchanged read_write_word writeN_outside)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def copyClock : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
def loadDeadline : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}), 4⟩
def subtractClock : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩
def deadlineBranch : Instr := ⟨.jcc .ae 2, 2⟩
def clearDelta : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def delta (deadline now : Val) : Val := if now.toNat ≤ deadline.toNat then deadline - now else 0

def copiedClock (u : Cpu) : Cpu := step copyClock u
def loadedDeadline (u : Cpu) : Cpu := step loadDeadline (copiedClock u)
def subtractedClock (u : Cpu) : Cpu := step subtractClock (loadedDeadline u)
def branchedDeadline (u : Cpu) : Cpu := step deadlineBranch (subtractedClock u)
def clippedDelta (deadline now : Val) (u : Cpu) : Cpu :=
  if now.toNat ≤ deadline.toNat then branchedDeadline u else step clearDelta (branchedDeadline u)

theorem deadline_word {g table socket deadline s u} (e : Entry g table socket deadline s)
    (stable : Frame s u) : u.mem.readSize .q s.regs.rsi = deadline.toBitVec := by
  rw [← e.deadlineEncoding]
  apply read_word_unchanged
  intro i fit
  apply stable
  apply e.inputApart (deadlineRegion s) (by simp)
  exact Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp)) fit

theorem clock_copy {s u : Cpu} (pc : u.rip = pcAt s.rip ⟨11, by decide⟩) (live : u.ms = none) :
    copiedClock u =
      { u with regs := {u.regs with rcx := u.regs.rax}, rip := pcAt s.rip ⟨12, by decide⟩ } := by
  simp [copiedClock, copyClock, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get, Regs.set,
    Value.writeView, pc, pcAt, offsets, BitVec.add_assoc]

theorem deadline_load {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨12, by decide⟩) (live : u.ms = none)
    (ptr : u.regs.rbp = s.regs.rsi) (stable : Frame s u) :
    step loadDeadline u =
      { u with regs := {u.regs with rax := deadline.toBitVec}, rip := pcAt s.rip ⟨13, by decide⟩ } := by
  simp [loadDeadline, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get, Regs.set, Value.writeView,
    Ea.addr, Ea.offset, Cpu.readMem, ptr, pc, pcAt, offsets, BitVec.add_assoc, deadline_word e stable]

theorem clock_subtract {s u : Cpu} (pc : u.rip = pcAt s.rip ⟨13, by decide⟩) (live : u.ms = none) :
    step subtractClock u =
      { u with
        regs := {u.regs with rax := u.regs.rax - u.regs.rcx}
        flags := Flags.sub .q u.regs.rax u.regs.rcx u.flags
        rip := pcAt s.rip ⟨14, by decide⟩ } := by
  simp [subtractClock, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get, Regs.set,
    Value.writeView, Flags.subResult, Value.trunc, Size.mask, pc, pcAt, offsets, BitVec.add_assoc]
  have mask : 18446744073709551615#64 = BitVec.allOnes 64 := rfl
  simp only [mask, BitVec.and_allOnes, and_self]

theorem branch_deadline {g table socket deadline s u} (e : Entry g table socket deadline s)
    (now : Val) (pc : u.rip = pcAt s.rip ⟨14, by decide⟩) (live : u.ms = none)
    (flags : u.flags.cf = decide (deadline.toBitVec.toNat < now.toNat)) :
    step deadlineBranch u =
      {u with rip := if now.toNat ≤ deadline.toBitVec.toNat then pcAt s.rip ⟨16, by decide⟩
        else pcAt s.rip ⟨15, by decide⟩} := by
  have target : u.rip + 2 + 2 = pcAt s.rip ⟨16, by decide⟩ := by
    rw [pc]
    simp [pcAt, offsets, BitVec.add_assoc]
  have canon : canonical (u.rip + 2 + 2) = true := by
    rw [target]
    exact (e.codeGrant _ (.inl (inText e.codeValid ⟨16, by decide⟩))).2
  rw [deadlineBranch, step_jcc .ae 2 live (fun _ => canon)]
  have eval : Cc.ae.eval u.flags = decide (now.toNat ≤ deadline.toBitVec.toNat) := by
    change (!u.flags.cf) = _
    rw [flags]
    by_cases reached : now.toNat ≤ deadline.toNat
    · simp [reached, show ¬ deadline.toNat < now.toNat by omega]
    · simp [reached, show deadline.toNat < now.toNat by omega]
  change {u with rip := if Cc.ae.eval u.flags then u.rip + 2 + 2 else u.rip + 2} = _
  rw [eval, target, pc]
  simp [pcAt, offsets, BitVec.add_assoc]

def deltaTrace (deadline now : Val) (u : Cpu) : List Observation :=
  [.user (observe u copyClock), .user (observe (copiedClock u) loadDeadline),
    .user (observe (loadedDeadline u) subtractClock), .user (observe (subtractedClock u) deadlineBranch)] ++
    if now.toNat ≤ deadline.toNat then [] else [.user (observe (branchedDeadline u) clearDelta)]

theorem interval_clip {g table socket deadline s u} (e : Entry g table socket deadline s)
    (now : Val) (pc : u.rip = pcAt s.rip ⟨11, by decide⟩) (live : u.ms = none)
    (ptr : u.regs.rbp = s.regs.rsi) (stable : Frame s u) (clock : u.regs.rax = now) :
    let v := clippedDelta deadline.toBitVec now u
    Replay s.rip (continuation s) s.regs.rsp u (deltaTrace deadline.toBitVec now u) [] v ∧
      v.rip = pcAt s.rip ⟨16, by decide⟩ ∧ v.mem = u.mem ∧ v.ms = none ∧
      v.regs = {u.regs with rcx := now, rax := delta deadline.toBitVec now} ∧
      v.flags.df = u.flags.df ∧ TraceWithin s (deltaTrace deadline.toBitVec now u) := by
  have a := clock_copy pc live
  have b : loadedDeadline u =
      {u with
        regs := {u.regs with rcx := now, rax := deadline.toBitVec}
        rip := pcAt s.rip ⟨13, by decide⟩} := by
    unfold loadedDeadline
    rw [deadline_load e (by rw [a]) (by simpa [a]) (by simpa [a] using ptr)
      (by simpa [Frame, a] using stable)]
    rw [a, clock]
  have c : subtractedClock u =
      {u with
        regs := {u.regs with rcx := now, rax := deadline.toBitVec - now}
        flags := Flags.sub .q deadline.toBitVec now u.flags
        rip := pcAt s.rip ⟨14, by decide⟩} := by
    unfold subtractedClock
    rw [clock_subtract (by rw [b]) (by simpa [b]), b]
  have cf : (subtractedClock u).flags.cf = decide (deadline.toBitVec.toNat < now.toNat) := by
    rw [c]
    have mask (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
    simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, mask]
  have d := branch_deadline e now (by rw [c]) (by simpa [c]) cf
  have runsA : Replay s.rip (continuation s) s.regs.rsp u [.user (observe u copyClock)] [] (copiedClock u) :=
    ordinary_step e ⟨11, by decide⟩ _ rfl live stable pc rfl
  have runsB : Replay s.rip (continuation s) s.regs.rsp (copiedClock u)
      [.user (observe (copiedClock u) loadDeadline)] [] (loadedDeadline u) :=
    ordinary_step e ⟨12, by decide⟩ _ rfl (by simpa [a]) (by simpa [Frame, a] using stable) (by rw [a]) rfl
  have runsC : Replay s.rip (continuation s) s.regs.rsp (loadedDeadline u)
      [.user (observe (loadedDeadline u) subtractClock)] [] (subtractedClock u) :=
    ordinary_step e ⟨13, by decide⟩ _ rfl (by simpa [b]) (by simpa [Frame, b] using stable) (by rw [b]) rfl
  have runsD : Replay s.rip (continuation s) s.regs.rsp (subtractedClock u)
      [.user (observe (subtractedClock u) deadlineBranch)] [] (branchedDeadline u) :=
    ordinary_step e ⟨14, by decide⟩ _ rfl (by simpa [c]) (by simpa [Frame, c] using stable) (by rw [c]) rfl
  have all := runsA.append (runsB.append (runsC.append runsD))
  have copyPC : (copiedClock u).rip = pcAt s.rip ⟨12, by decide⟩ := by rw [a]
  have loadPC : (loadedDeadline u).rip = pcAt s.rip ⟨13, by decide⟩ := by rw [b]
  have subPC : (subtractedClock u).rip = pcAt s.rip ⟨14, by decide⟩ := by rw [c]
  have deadlineRead : ReadsSpan s s.regs.rsi 8 := by
    intro i fit
    exact .inr (.inr (.inr (Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp)) fit)))
  have lead : TraceWithin s
      [.user (observe u copyClock), .user (observe (copiedClock u) loadDeadline),
        .user (observe (loadedDeadline u) subtractClock), .user (observe (subtractedClock u) deadlineBranch)] := by
    intro obs occurs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at occurs
    rcases occurs with rfl | rfl | rfl | rfl
    · exact ⟨parent_fetch_within (length := 3) e pc (by decide), AccessWithin.noData rfl rfl⟩
    · refine ⟨parent_fetch_within (length := 4) e copyPC (by decide), AccessWithin.readOnly ?_ rfl deadlineRead⟩
      simp [observe, loadDeadline, Ea.addr, Ea.offset, Regs.get, Size.bytes, a, ptr]
    · exact ⟨parent_fetch_within (length := 3) e loadPC (by decide), AccessWithin.noData rfl rfl⟩
    · exact ⟨parent_fetch_within (length := 2) e subPC (by decide), AccessWithin.noData rfl rfl⟩
  change Replay _ _ _ _ _ _ _ ∧ _
  change branchedDeadline u = _ at d
  rw [c] at d
  by_cases beyond : now.toNat ≤ deadline.toNat
  · refine ⟨by simpa [deltaTrace, clippedDelta, beyond] using all, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, by simpa [deltaTrace, beyond] using lead⟩
    all_goals simp [clippedDelta, beyond, d, delta, Flags.sub, Flags.fromResult, live]
  · have runClear : Replay s.rip (continuation s) s.regs.rsp (branchedDeadline u)
        [.user (observe (branchedDeadline u) clearDelta)] [] (step clearDelta (branchedDeadline u)) :=
      ordinary_step e ⟨15, by decide⟩ _ rfl (by simpa [d]) (by simpa [Frame, d] using stable)
        (by simp [d, beyond]) rfl
    refine ⟨by simpa [deltaTrace, clippedDelta, beyond] using all.append runClear, ?_⟩
    have lastPC : (branchedDeadline u).rip = pcAt s.rip ⟨15, by decide⟩ := by simp [d, beyond]
    have last : TraceWithin s [.user (observe (branchedDeadline u) clearDelta)] :=
      .single ⟨parent_fetch_within (length := 2) e lastPC (by decide), AccessWithin.noData rfl rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, by simpa [deltaTrace, beyond] using lead.append last⟩
    all_goals simp [clippedDelta, beyond, d, delta, clearDelta, step, wellFormed2, Operand.isMem, Cpu.stopped,
      live, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand,
      Regs.get, Regs.set, Value.writeView, Value.trunc, Flags.sub, Flags.logic, Flags.fromResult, pcAt, offsets,
      BitVec.add_assoc]

def saveDelta : Instr := ⟨.mov .q (.reg .r14) (.reg .rax), 3⟩
def clearHigh : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
def thousand : Instr := ⟨.mov .d (.reg .rcx) (.imm 1000), 5⟩
def splitDelta : Instr := ⟨.muldiv .div .q (.reg .rcx), 3⟩

def savedDelta (u : Cpu) : Cpu := step saveDelta u
def clearedHigh (u : Cpu) : Cpu := step clearHigh (savedDelta u)
def loadedThousand (u : Cpu) : Cpu := step thousand (clearedHigh u)
def splitDuration (u : Cpu) : Cpu := step splitDelta (loadedThousand u)

theorem split_delta_value (value : Val) :
    Value.divPairU .q 0 value 1000 =
      some (BitVec.ofNat 64 (value.toNat / 1000), BitVec.ofNat 64 (value.toNat % 1000)) := by
  have bound : ¬value.toNat / 1000 ≥ 2^64 := by
    have h := value.isLt
    have d := Nat.div_le_self value.toNat 1000
    omega
  simp [Value.divPairU, Value.dividendU, Value.uval, Size.bits, bound]

def splitTrace (u : Cpu) : List Observation :=
  [.user (observe u saveDelta), .user (observe (savedDelta u) clearHigh),
    .user (observe (clearedHigh u) thousand), .user (observe (loadedThousand u) splitDelta)]

theorem split_relative_duration {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨16, by decide⟩) (live : u.ms = none) (stable : Frame s u) :
    let v := splitDuration u
    Replay s.rip (continuation s) s.regs.rsp u (splitTrace u) [] v ∧
      v.rip = pcAt s.rip ⟨20, by decide⟩ ∧ v.mem = u.mem ∧ v.ms = none ∧
      v.regs = {u.regs with
        rax := BitVec.ofNat 64 (u.regs.rax.toNat / 1000)
        rcx := 1000
        rdx := BitVec.ofNat 64 (u.regs.rax.toNat % 1000)
        r14 := u.regs.rax} ∧
      v.flags.df = u.flags.df ∧ TraceWithin s (splitTrace u) := by
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have a : savedDelta u =
      {u with regs := {u.regs with r14 := u.regs.rax}, rip := pcAt s.rip ⟨17, by decide⟩} := by
    simp [savedDelta, saveDelta, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get, Regs.set, Value.writeView,
      pc, pcAt, offsets, BitVec.add_assoc]
  have b : (clearedHigh u).rip = pcAt s.rip ⟨18, by decide⟩ ∧ (clearedHigh u).mem = u.mem ∧
      (clearedHigh u).ms = none ∧
      (clearedHigh u).regs = {u.regs with rdx := 0, r14 := u.regs.rax} ∧
      (clearedHigh u).flags.df = u.flags.df := by
    simp [clearedHigh, a, clearHigh, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Regs.get, Regs.set,
      Value.writeView, Value.trunc, Flags.logic, Flags.fromResult, pcAt, offsets, BitVec.add_assoc]
  obtain ⟨bp, bm, bl, br, bf⟩ := b
  have c : (loadedThousand u).rip = pcAt s.rip ⟨19, by decide⟩ ∧ (loadedThousand u).mem = u.mem ∧
      (loadedThousand u).ms = none ∧
      (loadedThousand u).regs = {u.regs with rcx := 1000, rdx := 0, r14 := u.regs.rax} ∧
      (loadedThousand u).flags.df = u.flags.df := by
    unfold loadedThousand thousand
    rw [step_mov_reg_imm .d .rcx 1000 bl]
    simp [Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask,
      bp, bm, bl, br, bf, pcAt, offsets, BitVec.add_assoc]
  obtain ⟨cp, cm, cl, cr, cf⟩ := c
  have runA : Replay s.rip (continuation s) s.regs.rsp u [.user (observe u saveDelta)] [] (savedDelta u) :=
    ordinary_step e ⟨16, by decide⟩ _ rfl live stable pc rfl
  have runB : Replay s.rip (continuation s) s.regs.rsp (savedDelta u)
      [.user (observe (savedDelta u) clearHigh)] [] (clearedHigh u) :=
    ordinary_step e ⟨17, by decide⟩ _ rfl (by simpa [a]) (by simpa [Frame, a] using stable) (by rw [a]) rfl
  have runC : Replay s.rip (continuation s) s.regs.rsp (clearedHigh u)
      [.user (observe (clearedHigh u) thousand)] [] (loadedThousand u) :=
    ordinary_step e ⟨18, by decide⟩ _ rfl bl (by simpa [Frame, bm] using stable) bp rfl
  have runD : Replay s.rip (continuation s) s.regs.rsp (loadedThousand u)
      [.user (observe (loadedThousand u) splitDelta)] [] (splitDuration u) :=
    ordinary_step e ⟨19, by decide⟩ _ rfl cl (by simpa [Frame, cm] using stable) cp rfl
  have inside : TraceWithin s (splitTrace u) := by
    intro obs h
    simp only [splitTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨parent_fetch_within (length := 3) e pc (by decide), AccessWithin.noData rfl rfl⟩
    · have site : (savedDelta u).rip = pcAt s.rip ⟨17, by decide⟩ := by rw [a]
      exact ⟨parent_fetch_within (length := 2) e site (by decide), AccessWithin.noData rfl rfl⟩
    · exact ⟨parent_fetch_within (length := 5) e bp (by decide), AccessWithin.noData rfl rfl⟩
    · exact ⟨parent_fetch_within (length := 3) e cp (by decide), AccessWithin.noData rfl rfl⟩
  refine ⟨runA.append (runB.append (runC.append runD)), ?_, ?_, ?_, ?_, ?_, inside⟩
  all_goals
    simp [splitDuration, splitDelta, step, Cpu.stopped, cl, Cpu.readOperand, Cpu.getReg, Cpu.mdHi,
    Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.trunc, Size.mask,
    cr, full, split_delta_value, Cpu.undefBit, Oracle.draw, cp, cm, cf, pcAt, offsets, BitVec.add_assoc]
  all_goals
    have q := split_delta_value u.regs.rax
    change Value.divPairU .q 0#64 u.regs.rax 1000#64 = _ at q
    rw [q]
    try simp [cl, cf, Flags.divFlags, Flags.allSixUndef]

def secondsPointer (u : Cpu) : Val := u.regs.rsp + 144
def nanosecondsPointer (u : Cpu) : Val := u.regs.rsp + 152
def timespecSeconds : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 144}) (.reg .rax), 8⟩
def scaleNanoseconds : Instr := ⟨.imulr .q .rdx (.reg .rdx) (some 1000000), 7⟩
def timespecNanoseconds : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 152}) (.reg .rdx), 8⟩
def selectTimespec : Instr := ⟨.lea .q .rdx {base := some .rsp, disp := 144}, 8⟩

def savedSeconds (u : Cpu) : Cpu := step timespecSeconds u
def scaledNanoseconds (u : Cpu) : Cpu := step scaleNanoseconds (savedSeconds u)
def savedNanoseconds (u : Cpu) : Cpu := step timespecNanoseconds (scaledNanoseconds u)
def selectedTimespec (u : Cpu) : Cpu := step selectTimespec (savedNanoseconds u)

theorem timespec_write_frame {g table socket deadline s u} (e : Entry g table socket deadline s)
    (stable : Frame s u) (sp : u.regs.rsp = s.regs.rsp - 216) (offset : Nat)
    (fit : offset + 8 ≤ 216) (value : Val) :
    ∀ a, ¬ Writes s a →
      (u.mem.writeSize .q (u.regs.rsp + BitVec.ofNat 64 offset) value).read a = s.mem.read a := by
  intro a outside
  unfold Mem.writeSize
  rw [writeN_outside, stable a outside]
  intro j byte equal
  have inside := stack_span e (width := 216) (off := offset) (i := j) (by decide) (by change j < 8 at byte; omega)
  change (frame s.regs.rsp).Contains (s.regs.rsp - 216 + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) at inside
  rw [← sp] at inside
  exact outside (.inl (equal ▸ inside))

private theorem imul_low (x y : Val) (hx : Value.msb .q x = false)
    (hy : Value.msb .q y = false) :
    (Value.imulPair .q x y).1 = x * y := by
  have trunc64 (v : Val) : Value.trunc .q v = v := BitVec.and_allOnes
  simp only [Value.imulPair, Value.sval, hx, hy, Bool.false_eq_true, if_false, Value.uval,
    trunc64, Size.bits]
  rw [← Int.natCast_mul, show (2^128 : Int) = (↑(2^128 : Nat) : Int) by rfl,
    Int.ofNat_mod_ofNat, Int.toNat_natCast, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))]
  exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_mul])

theorem scale_milliseconds (value : Val) (fit : value.toNat < 1000) :
    (Value.imulPair .q value 1000000).1 = value * 1000000 := by
  have msb : value.msb = false := by
    apply Bool.eq_false_iff.mpr
    intro set
    have large := BitVec.msb_eq_true_iff_two_mul_ge.mp set
    omega
  exact imul_low value 1000000 msb (by decide)

private theorem qmask (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

theorem seconds_store {s u : Cpu} (pc : u.rip = pcAt s.rip ⟨20, by decide⟩) (live : u.ms = none) :
    savedSeconds u = {u with
      mem := u.mem.writeSize .q (secondsPointer u) u.regs.rax
      rip := pcAt s.rip ⟨21, by decide⟩} := by
  unfold savedSeconds timespecSeconds
  rw [step_mov_mem_reg .q _ .rax live rfl]
  simp [Ea.addr, Ea.offset, Value.trunc, Cpu.getReg, Regs.get, show Size.q.mask = BitVec.allOnes 64 from rfl, qmask, secondsPointer, pc, pcAt, offsets, BitVec.add_assoc]

theorem nanos_scale {s u : Cpu} (pc : u.rip = pcAt s.rip ⟨21, by decide⟩) (live : u.ms = none)
    (fit : u.regs.rdx.toNat < 1000) :
    let v := step scaleNanoseconds u
    v.rip = pcAt s.rip ⟨22, by decide⟩ ∧ v.mem = u.mem ∧ v.ms = none ∧
      v.regs = {u.regs with rdx := u.regs.rdx * 1000000} ∧ v.flags.df = u.flags.df := by
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp [scaleNanoseconds, step, Cpu.stopped, live, Cpu.getReg, Cpu.readOperand, Cpu.setFlags, Cpu.setReg,
    Cpu.setRip, Regs.set, Regs.get, Value.trunc, Size.mask, full, Cpu.undefBit, Oracle.draw,
    imulrEncodable, Flags.mulFlags, pc, pcAt, offsets, BitVec.add_assoc]
  have mul := scale_milliseconds u.regs.rdx fit
  change (Value.imulPair .q u.regs.rdx 1000000#64).1 = _ at mul
  simp [mul, show (Size.q != Size.b) = true from rfl]

theorem nanos_store {s u : Cpu} (pc : u.rip = pcAt s.rip ⟨22, by decide⟩) (live : u.ms = none) :
    step timespecNanoseconds u = {u with
      mem := u.mem.writeSize .q (nanosecondsPointer u) u.regs.rdx
      rip := pcAt s.rip ⟨23, by decide⟩} := by
  unfold timespecNanoseconds
  rw [step_mov_mem_reg .q _ .rdx live rfl]
  simp [Ea.addr, Ea.offset, Value.trunc, Cpu.getReg, Regs.get, show Size.q.mask = BitVec.allOnes 64 from rfl, qmask, nanosecondsPointer, pc, pcAt, offsets,
    BitVec.add_assoc]

theorem timespec_address {s u : Cpu} (pc : u.rip = pcAt s.rip ⟨23, by decide⟩) (live : u.ms = none) :
    step selectTimespec u = {u with
      regs := {u.regs with rdx := secondsPointer u}
      rip := pcAt s.rip ⟨24, by decide⟩} := by
  unfold selectTimespec
  rw [step_lea .q .rdx _ live rfl]
  simp [Ea.offset, Regs.get, Regs.set, Value.writeView, secondsPointer, pc, pcAt, offsets,
    BitVec.add_assoc]

def timespecTrace (u : Cpu) : List Observation :=
  [.user (observe u timespecSeconds), .user (observe (savedSeconds u) scaleNanoseconds),
    .user (observe (scaledNanoseconds u) timespecNanoseconds),
    .user (observe (savedNanoseconds u) selectTimespec)]

theorem encode_timespec {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨20, by decide⟩) (live : u.ms = none) (stable : Frame s u)
    (sp : u.regs.rsp = s.regs.rsp - 216) (fit : u.regs.rdx.toNat < 1000) :
    let v := selectedTimespec u
    Replay s.rip (continuation s) s.regs.rsp u (timespecTrace u) [] v ∧
      v.rip = pcAt s.rip ⟨24, by decide⟩ ∧ v.ms = none ∧
      v.regs = {u.regs with rdx := secondsPointer u} ∧ v.flags.df = u.flags.df ∧
      v.mem = (u.mem.writeSize .q (secondsPointer u) u.regs.rax).writeSize .q
        (nanosecondsPointer u) (u.regs.rdx * 1000000) ∧ Frame s v ∧ TraceWithin s (timespecTrace u) := by
  have a := seconds_store pc live
  obtain ⟨bp, bm, bl, br, bf⟩ := nanos_scale (s := s) (u := savedSeconds u)
    (by rw [a]) (by simpa [a]) (by simpa [a] using fit)
  change (scaledNanoseconds u).rip = _ at bp
  change (scaledNanoseconds u).mem = _ at bm
  change (scaledNanoseconds u).ms = _ at bl
  change (scaledNanoseconds u).regs = _ at br
  change (scaledNanoseconds u).flags.df = _ at bf
  have stableA : Frame s (savedSeconds u) := by
    rw [a]
    exact timespec_write_frame e stable sp 144 (by decide) u.regs.rax
  have stableB : Frame s (scaledNanoseconds u) := by
    intro addr outside
    rw [bm]
    exact stableA addr outside
  have c := nanos_store (s := s) bp bl
  change savedNanoseconds u = _ at c
  have stableC : Frame s (savedNanoseconds u) := by
    rw [c]
    apply timespec_write_frame e stableB (by simpa [br, a] using sp) 152 (by decide)
  have d := timespec_address (s := s) (u := savedNanoseconds u) (by rw [c]) (by simpa [c])
  change selectedTimespec u = _ at d
  have runA : Replay s.rip (continuation s) s.regs.rsp u [.user (observe u timespecSeconds)] [] (savedSeconds u) :=
    ordinary_step e ⟨20, by decide⟩ _ rfl live stable pc rfl
  have runB : Replay s.rip (continuation s) s.regs.rsp (savedSeconds u)
      [.user (observe (savedSeconds u) scaleNanoseconds)] [] (scaledNanoseconds u) :=
    ordinary_step e ⟨21, by decide⟩ _ rfl (by simpa [a]) stableA (by rw [a]) rfl
  have runC : Replay s.rip (continuation s) s.regs.rsp (scaledNanoseconds u)
      [.user (observe (scaledNanoseconds u) timespecNanoseconds)] [] (savedNanoseconds u) :=
    ordinary_step e ⟨22, by decide⟩ _ rfl bl stableB bp rfl
  have runD : Replay s.rip (continuation s) s.regs.rsp (savedNanoseconds u)
      [.user (observe (savedNanoseconds u) selectTimespec)] [] (selectedTimespec u) :=
    ordinary_step e ⟨23, by decide⟩ _ rfl (by simpa [c]) stableC (by rw [c]) rfl
  refine ⟨runA.append (runB.append (runC.append runD)), ?_⟩
  have finalPC : (selectedTimespec u).rip = pcAt s.rip ⟨24, by decide⟩ := by rw [d]
  have finalLive : (selectedTimespec u).ms = none := by simpa [d, c] using bl
  have finalRegs : (selectedTimespec u).regs = {u.regs with rdx := secondsPointer u} := by
    simp [d, c, br, a, secondsPointer]
  have finalDF : (selectedTimespec u).flags.df = u.flags.df := by simpa [d, c, a] using bf
  have finalMem : (selectedTimespec u).mem = (u.mem.writeSize .q (secondsPointer u) u.regs.rax).writeSize .q
      (nanosecondsPointer u) (u.regs.rdx * 1000000) := by
    simp [d, c, br, bm, a, nanosecondsPointer]
  have stackWrite (off : Nat) (fit : off + 8 ≤ 216) :
      WritesSpan s (u.regs.rsp + BitVec.ofNat 64 off) 8 := by
    intro i h
    left
    rw [sp]
    exact stack_span e (width := 216) (by decide) (by omega)
  refine ⟨finalPC, finalLive, finalRegs, finalDF, finalMem, by simpa [Frame, d] using stableC, ?_⟩
  intro obs listed
  simp only [timespecTrace, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact ⟨parent_fetch_within (length := 8) e pc (by decide),
      AccessWithin.writeOnly rfl (by simp [observe, timespecSeconds, Ea.addr, Ea.offset, Regs.get, Size.bytes])
        (stackWrite 144 (by decide))⟩
  · have site : (savedSeconds u).rip = pcAt s.rip ⟨21, by decide⟩ := by rw [a]
    exact ⟨parent_fetch_within (length := 7) e site (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (length := 8) e bp (by decide),
      AccessWithin.writeOnly rfl (by simp [observe, timespecNanoseconds, Ea.addr, Ea.offset, Regs.get, Size.bytes, br, a])
        (stackWrite 152 (by decide))⟩
  · have site : (savedNanoseconds u).rip = pcAt s.rip ⟨23, by decide⟩ := by rw [c]
    exact ⟨parent_fetch_within (length := 8) e site (by decide), AccessWithin.noData rfl rfl⟩

def finiteSetup (deadline now : Val) (u : Cpu) : Cpu :=
  selectedTimespec (splitDuration (clippedDelta deadline now u))

def finiteSetupTrace (deadline now : Val) (u : Cpu) : List Observation :=
  deltaTrace deadline now u ++ splitTrace (clippedDelta deadline now u) ++
    timespecTrace (splitDuration (clippedDelta deadline now u))

theorem finite_wait_setup {g table socket deadline s u} (e : Entry g table socket deadline s)
    (now : Val) (pc : u.rip = pcAt s.rip ⟨11, by decide⟩) (live : u.ms = none)
    (ptr : u.regs.rbp = s.regs.rsi) (stable : Frame s u) (clock : u.regs.rax = now)
    (sp : u.regs.rsp = s.regs.rsp - 216) :
    let d := delta deadline.toBitVec now
    let v := finiteSetup deadline.toBitVec now u
    Replay s.rip (continuation s) s.regs.rsp u (finiteSetupTrace deadline.toBitVec now u) [] v ∧
      v.rip = pcAt s.rip ⟨24, by decide⟩ ∧ v.ms = none ∧ Frame s v ∧
      v.regs = {u.regs with
        rax := BitVec.ofNat 64 (d.toNat / 1000)
        rcx := 1000
        rdx := secondsPointer u
        r14 := d} ∧
      v.flags.df = u.flags.df ∧
      v.mem.readSize .q (secondsPointer u) = BitVec.ofNat 64 (d.toNat / 1000) ∧
      v.mem.readSize .q (nanosecondsPointer u) = BitVec.ofNat 64 (d.toNat % 1000) * 1000000 ∧
      LocalFrame s u.mem v.mem ∧ TraceWithin s (finiteSetupTrace deadline.toBitVec now u) := by
  let t := clippedDelta deadline.toBitVec now u
  let q := splitDuration t
  obtain ⟨ar, ap, am, al, ag, af, aw⟩ := interval_clip e now pc live ptr stable clock
  change t.mem = u.mem at am
  change t.regs = {u.regs with rcx := now, rax := delta deadline.toBitVec now} at ag
  have atFrame : Frame s t := by simpa [Frame, am] using stable
  obtain ⟨br, bp, bm, bl, bg, bf, bw⟩ := split_relative_duration e ap al atFrame
  change q.mem = t.mem at bm
  change q.regs = {t.regs with
    rax := BitVec.ofNat 64 (t.regs.rax.toNat / 1000)
    rcx := 1000
    rdx := BitVec.ofNat 64 (t.regs.rax.toNat % 1000)
    r14 := t.regs.rax} at bg
  have bFrame : Frame s q := by simpa [Frame, bm] using atFrame
  have bsp : q.regs.rsp = s.regs.rsp - 216 := by simpa [bg, ag] using sp
  have fit : q.regs.rdx.toNat < 1000 := by
    have r := Nat.mod_lt t.regs.rax.toNat (by decide : 0 < 1000)
    simpa [bg, Nat.mod_eq_of_lt (show t.regs.rax.toNat % 1000 < 2 ^ 64 by omega)] using r
  obtain ⟨cr, cp, cl, cg, cf, cm, cFrame, cw⟩ := encode_timespec e bp bl bFrame bsp fit
  change (selectedTimespec q).regs = {q.regs with rdx := secondsPointer q} at cg
  have rax : t.regs.rax = delta deadline.toBitVec now := by rw [ag]
  have spq : q.regs.rsp = u.regs.rsp := bsp.trans sp.symm
  have pointers : secondsPointer q = secondsPointer u ∧ nanosecondsPointer q = nanosecondsPointer u := by
    simp [secondsPointer, nanosecondsPointer, spq]
  obtain ⟨ps, pn⟩ := pointers
  refine ⟨(ar.append br).append cr, cp, cl, cFrame, ?_, cf.trans (bf.trans af), ?_, ?_, ?_, (aw.append bw).append cw⟩
  · change (selectedTimespec q).regs = _
    simp [cg, bg, ag, rax, ps]
  · change (selectedTimespec q).mem.readSize .q (secondsPointer u) = _
    rw [cm, ps, pn]
    have keep : ((q.mem.writeSize .q (secondsPointer u) q.regs.rax).writeSize .q
        (nanosecondsPointer u) (q.regs.rdx * 1000000)).readSize .q (secondsPointer u) =
        (q.mem.writeSize .q (secondsPointer u) q.regs.rax).readSize .q (secondsPointer u) := by
      apply read_word_unchanged
      intro i hi
      apply writeN_outside
      intro j hj same
      change j < 8 at hj
      simp only [secondsPointer, nanosecondsPointer, BitVec.add_assoc, BitVec.add_right_inj] at same
      have x : (152 : BitVec 64) + BitVec.ofNat 64 j = 144 + BitVec.ofNat 64 i := same.symm
      have a := congrArg BitVec.toNat x
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
        show (152 : Val).toNat = 152 from rfl, show (144 : Val).toNat = 144 from rfl] at a
      rw [Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (show i < 2^64 by omega),
        Nat.mod_eq_of_lt (show 152+j < 2^64 by omega), Nat.mod_eq_of_lt (show 144+i < 2^64 by omega)] at a
      omega
    rw [keep, read_write_word]
    simp [bg, rax]
  · change (selectedTimespec q).mem.readSize .q (nanosecondsPointer u) = _
    rw [cm, pn, read_write_word]
    change q.regs.rdx * 1000000 = _
    simp [bg, rax]

  · change LocalFrame s u.mem (selectedTimespec q).mem
    rw [cm, bm, am, ps, pn]
    have one := local_stack_store e sp 144 8 (by decide) u.mem q.regs.rax
    have two := local_stack_store e sp 152 8 (by decide)
      (u.mem.writeSize .q (secondsPointer u) q.regs.rax) (q.regs.rdx * 1000000)
    exact one.trans two

end Discv5.ShellReceive.X86_64.Linux
