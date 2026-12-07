import Proofs.Discv5CloserX86_64
import Proofs.Discv5CloserEthLib

namespace Discv5.Model.Closer.X86_64

open X86 Discv5.Baseline
open Discv5.Reference.Closer (xor_right_inj)

set_option maxHeartbeats 450000

theorem Replay.trans {base : Address} {a b c : Cpu} {first second : List Observation}
    (head : Replay base a first b) (tail : Replay base b second c) :
    Replay base a (first ++ second) c := by
  induction head with
  | done => exact tail
  | next site here live fetched _ ih => exact .next site here live fetched (ih tail)

inductive FramedReplay (base : Address) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : FramedReplay base s [] s
  | next {s t final : Cpu} {event : Observation} {tail : List Observation}
      (step : Replay base s [event] t) (frame : Preserves s t)
      (rest : FramedReplay base t tail final) : FramedReplay base s (event :: tail) final

theorem FramedReplay.trans {base : Address} {a b c : Cpu} {first second : List Observation}
    (head : FramedReplay base a first b) (tail : FramedReplay base b second c) :
    FramedReplay base a (first ++ second) c := by
  induction head with
  | done => exact tail
  | next step frame _ ih => exact .next step frame (ih tail)

theorem FramedReplay.raw {base : Address} {s t : Cpu} {trace : List Observation}
    (run : FramedReplay base s trace t) : Replay base s trace t := by
  induction run with
  | done => exact .done _
  | next step _ _ ih => exact step.trans ih

theorem FramedReplay.kept {base : Address} {s t : Cpu} {trace : List Observation}
    (run : FramedReplay base s trace t) : Preserves s t := by
  induction run with
  | done => exact rfl
  | next _ frame _ ih => exact frame.trans ih

structure Cursor (base : Address) (site : Fin 18) (s : Cpu) : Prop where
  image : ImageLoaded base s.mem
  here : s.rip = sitePC base site
  live : s.ms = none

theorem Cursor.step {base : Address} {site : Fin 18} {s : Cpu}
    (start : Cursor base site s) (frame : Preserves s (retire site s)) :
    FramedReplay base s [observe (instructionAt site) s] (retire site s) :=
  .next (.next site start.here start.live (fetch_instruction start.image site start.here) (.done _)) frame (.done _)

theorem Cursor.move {base : Address} {here next : Fin 18} {s : Cpu} {regs : Regs} {ip : Address}
    (start : Cursor base here s) (effect : Effect s (retire here s) regs ip)
    (destination : ip = sitePC base next) :
    Cursor base next (retire here s) :=
  ⟨effect.frame.memory.symm ▸ start.image, effect.pc.trans destination, effect.frame.live.trans start.live⟩

theorem Cursor.forward {base : Address} {here next : Fin 18} {s : Cpu} {regs : Regs} {width : Nat}
    (start : Cursor base here s) (effect : Effect s (retire here s) regs (s.rip + BitVec.ofNat 64 width))
    (adjacent : offsets[here.val]! + width = offsets[next.val]!) :
    Cursor base next (retire here s) := by
  apply start.move effect
  rw [start.here, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private theorem setup_run {base : Address} {s : Cpu} (start : Cursor base 0 s) :
    let next := retire 0 s
    FramedReplay base s [(base, none)] next ∧ Cursor base 1 next ∧ next.regs = {s.regs with rcx := 0} := by
  have effect := setup s start.live
  have fetched := start.step effect.frame
  change FramedReplay base s [(s.rip, none)] (retire 0 s) at fetched
  have entryPC : s.rip = base := by simpa [sitePC, offsets] using start.here
  exact ⟨entryPC ▸ fetched, start.forward effect rfl, effect.registers⟩

private theorem addrA (s : Cpu) :
    observe (instructionAt 1) s = (s.rip, some (.inputWord (s.regs.rdi + s.regs.rcx))) := by
  change (s.rip, some (DataRead.inputWord (({base := some .rdi, index := some .rcx} : Ea).addr s (s.rip + 4)))) = _
  simp [Ea.addr, Ea.offset, Scale.toVal, Regs.get]

private theorem addrB (s : Cpu) :
    observe (instructionAt 2) s = (s.rip, some (.inputWord (s.regs.rsi + s.regs.rcx))) := by
  change (s.rip, some (DataRead.inputWord (({base := some .rsi, index := some .rcx} : Ea).addr s (s.rip + 4)))) = _
  simp [Ea.addr, Ea.offset, Scale.toVal, Regs.get]

private theorem addrTarget (s : Cpu) :
    observe (instructionAt 3) s = (s.rip, some (.inputWord (s.regs.rdx + s.regs.rcx))) := by
  change (s.rip, some (DataRead.inputWord (({base := some .rdx, index := some .rcx} : Ea).addr s (s.rip + 4)))) = _
  simp [Ea.addr, Ea.offset, Scale.toVal, Regs.get]

structure Scanned (s next : Cpu) (base : Address) (i : Nat) : Prop where
  regs : next.regs =
    { s.regs with
      rax := word s.mem s.regs.rdi i ^^^ word s.mem s.regs.rdx i
      r8 := word s.mem s.regs.rsi i ^^^ word s.mem s.regs.rdx i
      r9 := s.mem.readSize .q (s.regs.rdx + offset i) }
  carry : next.flags.cf = (word s.mem s.regs.rdi i ^^^ word s.mem s.regs.rdx i).ult
    (word s.mem s.regs.rsi i ^^^ word s.mem s.regs.rdx i)
  pc : next.rip = if word s.mem s.regs.rdi i = word s.mem s.regs.rsi i then sitePC base 10 else sitePC base 15

private theorem scan_run {base : Address} {s : Cpu} {i : Nat}
    (start : Cursor base 1 s) (index : s.regs.rcx = offset i)
    (branchValid : canonical (sitePC base 15) = true) :
    ∃ next, FramedReplay base s (scanTrace base s.regs.rdi s.regs.rsi s.regs.rdx i) next ∧ Scanned s next base i := by
  let s1 := retire 1 s
  let s2 := retire 2 s1
  let s3 := retire 3 s2
  let s4 := retire 4 s3
  let s5 := retire 5 s4
  let s6 := retire 6 s5
  let s7 := retire 7 s6
  let s8 := retire 8 s7
  let s9 := retire 9 s8
  have p1 := loadA s start.live
  have c1 : Cursor base 2 s1 := start.forward p1 rfl
  have p2 := loadB s1 c1.live
  have c2 : Cursor base 3 s2 := c1.forward p2 rfl
  have p3 := loadTarget s2 c2.live
  have c3 : Cursor base 4 s3 := c2.forward p3 rfl
  have p4 := xorA s3 c3.live
  have c4 : Cursor base 5 s4 := c3.forward p4 rfl
  have p5 := xorB s4 c4.live
  have c5 : Cursor base 6 s5 := c4.forward p5 rfl
  have p6 := swapA s5 c5.live
  have c6 : Cursor base 7 s6 := c5.forward p6 rfl
  have p7 := swapB s6 c6.live
  have c7 : Cursor base 8 s7 := c6.forward p7 rfl
  obtain ⟨p8, zf, cf⟩ := cmp s7 c7.live
  have c8 : Cursor base 9 s8 := c7.forward p8 rfl
  have destination : s8.rip + BitVec.ofNat 64 2 + 13#64 = sitePC base 15 := by
    rw [c8.here, sitePC, sitePC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have fallThrough : s8.rip + BitVec.ofNat 64 2 = sitePC base 10 := by
    rw [c8.here, sitePC, sitePC, BitVec.add_assoc]
    rfl
  have p9 : Effect s8 s9 s8.regs (if Cc.ne.eval s8.flags then sitePC base 15 else s8.rip + BitVec.ofNat 64 2) :=
    branch s8 .ne 2 13#64 (sitePC base 15) c8.live destination branchValid
  have read1 := start.step p1.frame
  have read2 := c1.step p2.frame
  have read3 := c2.step p3.frame
  rw [addrA, start.here, index] at read1
  rw [addrB, c1.here, p1.registers] at read2
  rw [addrTarget, c2.here, p2.registers, p1.registers] at read3
  have run4 := c3.step p4.frame
  have run5 := c4.step p5.frame
  have run6 := c5.step p6.frame
  have run7 := c6.step p7.frame
  have run8 := c7.step p8.frame
  have run9 := c8.step p9.frame
  change FramedReplay base s3 [(s3.rip, none)] s4 at run4
  change FramedReplay base s4 [(s4.rip, none)] s5 at run5
  change FramedReplay base s5 [(s5.rip, none)] s6 at run6
  change FramedReplay base s6 [(s6.rip, none)] s7 at run7
  change FramedReplay base s7 [(s7.rip, none)] s8 at run8
  change FramedReplay base s8 [(s8.rip, none)] s9 at run9
  rw [c3.here] at run4
  rw [c4.here] at run5
  rw [c5.here] at run6
  rw [c6.here] at run7
  rw [c7.here] at run8
  rw [c8.here] at run9
  have regs : s7.regs =
      { s.regs with
        rax := word s.mem s.regs.rdi i ^^^ word s.mem s.regs.rdx i
        r8 := word s.mem s.regs.rsi i ^^^ word s.mem s.regs.rdx i
        r9 := s.mem.readSize .q (s.regs.rdx + offset i) } := by
    rw [p7.registers, p6.registers, p5.registers, p4.registers, p3.registers, p2.registers, p1.registers,
      p2.frame.memory, p1.frame.memory, index]
    simp [word, bswap_xor]
  have equalBits : s8.flags.zf = decide (word s.mem s.regs.rdi i = word s.mem s.regs.rsi i) := by
    change s8.flags.zf = decide (word s.mem s.regs.rdi i = word s.mem s.regs.rsi i)
    rw [show s8.flags.zf = decide (s7.regs.rax = s7.regs.r8) from zf, regs]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using xor_right_inj (word s.mem s.regs.rdi i)
      (word s.mem s.regs.rsi i) (word s.mem s.regs.rdx i)
  have taken : s9.rip = if word s.mem s.regs.rdi i = word s.mem s.regs.rsi i then sitePC base 10 else sitePC base 15 := by
    rw [p9.pc, Cc.eval, equalBits, fallThrough]
    by_cases eq : word s.mem s.regs.rdi i = word s.mem s.regs.rsi i <;> simp [eq]
  refine ⟨s9, ?_, ⟨p9.registers.trans (p8.registers.trans regs), ?_, taken⟩⟩
  · simpa only [index] using read1.trans (read2.trans (read3.trans (run4.trans (run5.trans
      (run6.trans (run7.trans (run8.trans run9)))))))
  · have same : s9.flags = s8.flags := branch_flags s8 .ne 2 13#64 (sitePC base 15)
      c8.live destination branchValid
    rw [same, show s8.flags.cf = s7.regs.rax.ult s7.regs.r8 from cf, regs]

private theorem offset_next (i : Nat) : offset (i + 1) = offset i + 8#64 := by
  unfold offset
  rw [Nat.mul_succ, BitVec.ofNat_add]

private theorem advance_run {base : Address} {s : Cpu} {i : Nat}
    (start : Cursor base 10 s) (index : s.regs.rcx = offset i) (inside : i < 4)
    (loopValid : canonical (sitePC base 1) = true) :
    ∃ next, FramedReplay base s (advanceTrace base) next ∧
      next.regs = {s.regs with rcx := offset (i + 1)} ∧
      next.rip = if i + 1 < 4 then sitePC base 1 else sitePC base 13 := by
  let a := retire 10 s
  let b := retire 11 a
  let next := retire 12 b
  have ea := add_index s start.live
  have ca : Cursor base 11 a := start.forward ea rfl
  obtain ⟨eb, carry⟩ := cmp_index a ca.live
  have cb : Cursor base 12 b := ca.forward eb rfl
  have alignedRegs : a.regs = {s.regs with rcx := offset (i + 1)} := by
    rw [ea.registers, index, offset_next]
    rfl
  have natIndex : (offset (i + 1)).toNat = 8 * (i + 1) := by
    change (BitVec.ofNat 64 (8 * (i + 1))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have compare : b.flags.cf = decide (i + 1 < 4) := by
    change (retire 11 a).flags.cf = _
    rw [carry, alignedRegs]
    change decide ((offset (i + 1)).toNat < 32) = _
    rw [natIndex]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  have destination : b.rip + BitVec.ofNat 64 2 + (-39#64) = sitePC base 1 := by
    rw [cb.here, sitePC, sitePC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have fall : b.rip + BitVec.ofNat 64 2 = sitePC base 13 := by
    rw [cb.here, sitePC, sitePC, BitVec.add_assoc]
    rfl
  have en : Effect b next b.regs (if Cc.b.eval b.flags then sitePC base 1 else
      b.rip + BitVec.ofNat 64 2) := branch b .b 2 (-39#64) (sitePC base 1) cb.live destination loopValid
  have runA := start.step ea.frame
  have runB := ca.step eb.frame
  have runNext := cb.step en.frame
  change FramedReplay base s [(s.rip, none)] a at runA
  change FramedReplay base a [(a.rip, none)] b at runB
  change FramedReplay base b [(b.rip, none)] next at runNext
  rw [start.here] at runA
  rw [ca.here] at runB
  rw [cb.here] at runNext
  refine ⟨next, runA.trans (runB.trans runNext), en.registers.trans (eb.registers.trans alignedRegs), ?_⟩
  rw [en.pc, Cc.eval, compare, fall]
  simp only [decide_eq_true_eq]

structure Outcome (s final : Cpu) (value : Address) : Prop where
  returned : final.rip = s.mem.readSize .q s.regs.rsp
  stack : final.regs.rsp = s.regs.rsp + 8#64
  result : final.regs.rax = value

private theorem at_return {base : Address} {site : Fin 18} {s : Cpu} (start : Cursor base site s)
    (encoding : instructionAt site = ⟨.ret, 1⟩)
    (canReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ final, FramedReplay base s [(sitePC base site, some (.returnWord s.regs.rsp))] final ∧
      Outcome s final s.regs.rax := by
  have e : Effect s (retire site s) {s.regs with rsp := s.regs.rsp + 8}
      (s.mem.readSize .q s.regs.rsp) := by
    unfold retire
    rw [encoding]
    exact return_effect s start.live canReturn
  have run := start.step e.frame
  have observation : observe (instructionAt site) s = (sitePC base site, some (.returnWord s.regs.rsp)) := by
    rw [encoding, ← start.here]
    rfl
  rw [observation] at run
  exact ⟨_, run, e.pc, by rw [e.registers]; rfl, by rw [e.registers]⟩

private theorem equal_run {base : Address} {s : Cpu} (start : Cursor base 13 s)
    (canReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ final, FramedReplay base s (equalTrace base s.regs.rsp) final ∧ Outcome s final 0 := by
  let a := retire 13 s
  have e := zero s start.live
  have ca : Cursor base 14 a := start.forward e rfl
  obtain ⟨final, tail, returned⟩ := at_return ca rfl (by rwa [e.frame.memory, e.registers])
  have run := start.step e.frame
  change FramedReplay base s [(s.rip, none)] a at run
  rw [start.here] at run
  have stack : a.regs.rsp = s.regs.rsp := by rw [e.registers]
  have value : a.regs.rax = 0 := by rw [e.registers]
  rw [stack] at tail
  exact ⟨final, run.trans tail, by rw [returned.returned, e.frame.memory, stack],
    by rw [returned.stack, stack], returned.result.trans value⟩

private theorem low_result (previous : Address) (carry : Bool) :
    ((Value.writeView .b previous (if carry then 1 else 0)).setWidth 8).setWidth 64 =
      if carry then 1 else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have value (x : Address) :
      (((Value.writeView .b previous x).setWidth 8).setWidth 64).getLsbD i =
        (x.setWidth 8).getLsbD i := by
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Value.writeView_getLsbD_b]
    by_cases within : i < 8 <;> simp [within]
  rw [value]
  cases carry <;> simp [BitVec.getLsbD]

private theorem unequal_run {base : Address} {s : Cpu} (start : Cursor base 15 s)
    (canReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ final, FramedReplay base s (unequalTrace base s.regs.rsp) final ∧
      Outcome s final (if s.flags.cf then 1 else 0) := by
  let a := retire 15 s
  let b := retire 16 a
  have ea := set_below s start.live
  have ca : Cursor base 16 a := start.forward ea rfl
  have eb := extract_below a ca.live
  have cb : Cursor base 17 b := ca.forward eb rfl
  have frame := ea.frame.trans eb.frame
  have stack : b.regs.rsp = s.regs.rsp := by rw [eb.registers, ea.registers]
  obtain ⟨final, tail, returned⟩ := at_return cb rfl (by rwa [frame.memory, stack])
  have ra := start.step ea.frame
  have rb := ca.step eb.frame
  change FramedReplay base s [(s.rip, none)] a at ra
  change FramedReplay base a [(a.rip, none)] b at rb
  rw [start.here] at ra
  rw [ca.here] at rb
  rw [stack] at tail
  have value : b.regs.rax = if s.flags.cf then 1 else 0 := by
    rw [eb.registers, ea.registers]
    exact low_result s.regs.rax s.flags.cf
  exact ⟨final, ra.trans (rb.trans tail), by rw [returned.returned, frame.memory, stack],
    by rw [returned.stack, stack], returned.result.trans value⟩

private theorem loop_run {base : Address} {s : Cpu} (i n : Nat) (remaining : i + n = 4)
    (start : Cursor base (if n = 0 then 13 else 1) s) (index : s.regs.rcx = offset i)
    (branchValid : canonical (sitePC base 15) = true)
    (loopValid : canonical (sitePC base 1) = true)
    (canReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ final, FramedReplay base s (loopTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp
      (word s.mem s.regs.rdi) (word s.mem s.regs.rsi) i n) final ∧
      Outcome s final (Reference.Closer.scan
        (word s.mem s.regs.rdi) (word s.mem s.regs.rsi) (word s.mem s.regs.rdx) i n) := by
  induction n generalizing s i with
  | zero => exact equal_run (by simpa using start) canReturn
  | succ n ih =>
    have head : Cursor base 1 s := by simpa using start
    obtain ⟨checked, scan, scanned⟩ := scan_run head index branchValid
    have frame := scan.kept
    have knownReturn : canonical (checked.mem.readSize .q checked.regs.rsp) = true := by
      rwa [frame.memory, scanned.regs]
    by_cases equal : word s.mem s.regs.rdi i = word s.mem s.regs.rsi i
    · have scanEnd : Cursor base 10 checked :=
        ⟨frame.memory.symm ▸ head.image, by simpa [equal] using scanned.pc, frame.live.trans head.live⟩
      obtain ⟨next, advance, advancedRegs, advancedPC⟩ :=
        advance_run scanEnd (by rw [scanned.regs]; exact index) (by omega) loopValid
      have allFrame := frame.trans advance.kept
      have here : next.rip = sitePC base (if n = 0 then 13 else 1) := by
        rw [advancedPC]
        by_cases last : n = 0
        · have outside : ¬ i + 1 < 4 := by omega
          simp [last, outside]
        · have inside : i + 1 < 4 := by omega
          simp [last, inside]
      have nextStart : Cursor base (if n = 0 then 13 else 1) next :=
        ⟨allFrame.memory.symm ▸ head.image, here, allFrame.live.trans head.live⟩
      obtain ⟨final, tail, result⟩ := ih (i + 1) (by omega) nextStart
        (by rw [advancedRegs]) (by rwa [allFrame.memory, advancedRegs, scanned.regs])
      rw [allFrame.memory, advancedRegs, scanned.regs] at tail
      refine ⟨final, by simpa [loopTrace, equal] using scan.trans (advance.trans tail), ?_, ?_, ?_⟩
      · rw [result.returned, allFrame.memory, advancedRegs, scanned.regs]
      · rw [result.stack, advancedRegs, scanned.regs]
      · rw [result.result, allFrame.memory, advancedRegs, scanned.regs]
        simp [Reference.Closer.scan, equal]
    · have scanEnd : Cursor base 15 checked :=
        ⟨frame.memory.symm ▸ head.image, by simpa [equal] using scanned.pc, frame.live.trans head.live⟩
      obtain ⟨final, tail, result⟩ := unequal_run scanEnd knownReturn
      rw [scanned.regs] at tail
      refine ⟨final, by simpa [loopTrace, equal] using scan.trans tail, ?_, ?_, ?_⟩
      · rw [result.returned, frame.memory, scanned.regs]
      · rw [result.stack, scanned.regs]
      · rw [result.result, scanned.carry]
        simp [Reference.Closer.scan, equal]

theorem replay (s : Cpu) (loaded : ImageLoaded s.rip s.mem) (live : s.ms = none)
    (branchValid : canonical (sitePC s.rip 15) = true) (loopValid : canonical (sitePC s.rip 1) = true)
    (canReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ final, FramedReplay s.rip s (callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp s.mem) final ∧
      Outcome s final (Reference.Closer.compare
        (Reference.Closer.pack (word s.mem s.regs.rdi) 0 4)
        (Reference.Closer.pack (word s.mem s.regs.rsi) 0 4)
        (Reference.Closer.pack (word s.mem s.regs.rdx) 0 4)) := by
  have start : Cursor s.rip 0 s := ⟨loaded, by simp [sitePC, offsets], live⟩
  obtain ⟨setup, cursor, regs⟩ := setup_run start
  let next := retire 0 s
  have memory : next.mem = s.mem := setup.kept.memory
  change next.regs = _ at regs
  obtain ⟨final, tail, result⟩ := loop_run 0 4 (by decide) cursor (by rw [regs]; rfl)
    branchValid loopValid (by rwa [memory, regs])
  rw [memory, regs] at tail
  refine ⟨final, setup.trans tail, ?_, ?_, ?_⟩
  · rw [result.returned, memory, regs]
  · rw [result.stack, regs]
  · rw [result.result, memory, regs]
    exact (Reference.Closer.compare_words _ _ _).symm

end Discv5.Model.Closer.X86_64
