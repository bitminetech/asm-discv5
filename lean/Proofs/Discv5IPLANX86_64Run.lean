import Proofs.Discv5IPLANX86_64Steps
import Proofs.Discv5IPLAN
import Models.Discv5IPLANX86_64Path

namespace Discv5.IPLAN.X86_64
open X86

def dFlags (s : Cpu) (r : GPR) (imm : Val) : Flags :=
  Flags.sub .d (s.getReg .d r) (Value.trunc .d imm) s.flags

theorem dFlags_eq (s : Cpu) (r : GPR) (imm : Val) :
    (dFlags s r imm).zf = ((s.regs.get r).truncate 32 == imm.truncate 32) := by
  rw [dFlags, sub_zf_d]
  change ((Value.trunc .d (s.regs.get r)).truncate 32 == (Value.trunc .d imm).truncate 32) = _
  simp [low32, BitVec.truncate, BitVec.zeroExtend]

def dNext (s : Cpu) (r : GPR) (imm pc : Val) : Cpu := cmpFinal s (dFlags s r imm) pc

theorem testD {base stop : Val} {s : Cpu} (i j yes no : Site)
    (live : Live base stop s) (pc : s.rip = pcAt base i) (delta : Val)
    (goNext : offsets[i.val]! + (instructionAt i).len = offsets[j.val]!)
    (goYes : offsets[j.val]! + (instructionAt j).len + delta.toNat = offsets[yes.val]!)
    (goNo : offsets[j.val]! + (instructionAt j).len = offsets[no.val]!)
    (r : GPR) (imm : Val) (sense selected : Bool)
    (compare : instructionAt i = ⟨.bin .cmp .d (.reg r) (.imm imm), (instructionAt i).len⟩)
    (jump : instructionAt j = ⟨.jcc (testZF sense) delta, (instructionAt j).len⟩)
    (decision : (((s.regs.get r).truncate 32 == imm.truncate 32) == sense) = selected) :
    let target := if selected then yes else no
    Segment base stop s (dNext s r imm (pcAt base target))
      [observe s (instructionAt i), observe (cmpMid s (dFlags s r imm) (instructionAt i).len) (instructionAt j)] [i, j] := by
  have compared : step (instructionAt i) s = cmpMid s (dFlags s r imm) (instructionAt i).len := by
    conv => lhs; rw [compare]
    rw [step_cmp_reg_imm _ _ _ live.running]
    rfl
  have branch := branchPair i j yes no live pc delta goNext goYes goNo sense (dFlags s r imm) rfl compared jump
  have equal : ((dFlags s r imm).zf == sense) = selected := by rw [dFlags_eq, decision]
  let ready := if selected then yes else no
  change Segment base stop s (dNext s r imm (pcAt base (if (dFlags s r imm).zf == sense then yes else no))) _ _ at branch
  rw [equal] at branch
  exact branch

theorem octet_view (byte : BitVec 8) :
    (byte.zeroExtend 64).truncate 32 = byte.zeroExtend 32 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

theorem octet_test (a b : BitVec 8) :
    (a.zeroExtend 32 == b.zeroExtend 32) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro same
    have raw := congrArg (fun value : BitVec 32 => value.setWidth 8) same
    simpa [BitVec.zeroExtend] using raw
  · exact congrArg _

def tailAt (base stop : Val) (s : Cpu) (lan : Bool) (budget : Nat)
    (slots : List Site) (reads : List (Val × Nat) := []) : Prop :=
  ∃ t trace, Segment base stop s t trace slots ∧
    t.rip = stop ∧ t.regs.rax = (if lan then 1 else 0) ∧
    t.regs.rsp = s.regs.rsp + 8 ∧ trace.length ≤ budget ∧
    trace.filterMap Observation.read = reads ++ [(s.regs.rsp, 8)]

theorem tailAt.prepend {base stop : Val} {s m : Cpu} {head : List Observation}
    {slots tailSlots : List Site} {lan : Bool} {budget : Nat} {reads : List (Val × Nat)}
    (step : Segment base stop s m head slots)
    (sameSP : m.regs.rsp = s.regs.rsp) (tail : tailAt base stop m lan budget tailSlots reads) :
    tailAt base stop s lan (head.length + budget) (slots ++ tailSlots)
      (head.filterMap Observation.read ++ reads) := by
  obtain ⟨t, trace, segment, returned, result, stack, fits, readOrder⟩ := tail
  exact ⟨t, _, step.trans segment, returned, result, sameSP ▸ stack,
    by rw [List.length_append]; exact Nat.add_le_add_left fits _,
    by rw [List.filterMap_append, readOrder, sameSP, List.append_assoc]⟩

theorem tailAt.prepend_exact {base stop : Val} {s m : Cpu} {head : List Observation}
    {slots tailSlots : List Site} {lan : Bool} {budget : Nat} {reads headReads : List (Val × Nat)}
    (step : Segment base stop s m head slots) (sameSP : m.regs.rsp = s.regs.rsp)
    (expected : head.filterMap Observation.read = headReads)
    (tail : tailAt base stop m lan budget tailSlots reads) :
    tailAt base stop s lan (head.length + budget) (slots ++ tailSlots) (headReads ++ reads) :=
  expected ▸ tail.prepend step sameSP

theorem val_add_zero (v : Val) : v + (0 : Val) = v := BitVec.add_zero v

theorem tailAt.weaken {base stop : Val} {s : Cpu} {lan : Bool} {n m : Nat}
    {slots : List Site} {reads : List (Val × Nat)}
    (tail : tailAt base stop s lan n slots reads) (bound : n ≤ m) :
    tailAt base stop s lan m slots reads := by
  obtain ⟨t, trace, segment, returned, result, stack, fits, readOrder⟩ := tail
  exact ⟨t, trace, segment, returned, result, stack, Nat.le_trans fits bound, readOrder⟩

private theorem keep_result (s : Cpu) (v : Val) (len : Nat) :
    kept {s with regs := {s.regs with rax := v}, rip := s.rip + BitVec.ofNat 64 len} = kept s := rfl

theorem return_one {base stop : Val} {s : Cpu} (live : Live base stop s)
    (pc : s.rip = pcAt base 51) (link : continuation s = stop) :
    tailAt base stop s true 2 [51, 52] := by
  let mid : Cpu := {s with regs := {s.regs with rax := 1}, rip := s.rip + 5#64}
  have effect : step (instructionAt 51) s = mid := by
    have known := step_mov_reg_imm (s := s) (len := 5) .d .rax 1 live.running
    exact known
  have first := onSite 51 live pc effect (keep_result s 1 5)
  have next : mid.rip = pcAt base 52 := by
    change s.rip + 5#64 = _
    rw [pc]
    change base + 174#64 + 5#64 = base + 179#64
    rw [BitVec.add_assoc]
    rfl
  have last := retAt 52 (live.keep first.keep) next rfl link
  exact ⟨retState mid, _, first.trans last, link, rfl, rfl, Nat.le_refl 2, rfl⟩

theorem return_zero {base stop : Val} {s : Cpu} (live : Live base stop s)
    (pc : s.rip = pcAt base 49) (link : continuation s = stop) :
    tailAt base stop s false 2 [49, 50] := by
  let mid := step (instructionAt 49) s
  have x86 : instructionAt 49 = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  have resetEffect : mid = {
      s with
      regs := {s.regs with rax := 0}
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 2 } := by
    simp [mid, x86, step, live.running, Cpu.stopped, Op.lockIllegal, Cpu.undefBit, Cpu.setReg,
      Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Value.writeView, Value.trunc,
      Regs.set, Oracle.draw, wellFormed2, Operand.isMem]
  have frame : kept mid = kept s := by rw [resetEffect]; rfl
  have first := onSite 49 live pc (rfl : step (instructionAt 49) s = mid) frame
  have next : mid.rip = pcAt base 50 := by
    rw [resetEffect, pc]
    change base + 171#64 + 2#64 = base + 173#64
    rw [BitVec.add_assoc]
    rfl
  have slot : continuation mid = stop := by rw [resetEffect]; exact link
  have last := retAt 50 (live.keep first.keep) next rfl slot
  refine ⟨retState mid, _, first.trans last, slot, ?_, ?_, Nat.le_refl 2, ?_⟩
  · unfold retState; rw [resetEffect] <;> rfl
  · unfold retState; rw [resetEffect] <;> rfl
  · change ([observe s (instructionAt 49)] ++ [observe mid (instructionAt 50)]).filterMap
      Observation.read = []
      ++ [(s.regs.rsp, 8)]
    rw [resetEffect]
    rfl

private theorem octet_decision (s : Cpu) (r : GPR) (actual expected : BitVec 8)
    (known : s.regs.get r = actual.zeroExtend 64) (sense : Bool) :
    (((s.regs.get r).truncate 32 == (expected.zeroExtend 64).truncate 32) == sense) =
      ((actual == expected) == sense) := by
  rw [known, octet_view, octet_view, octet_test]

private theorem binary_read_byte (m : Mem) (a : Val) :
    m.readSize .b a = (m.read a).zeroExtend 64 := by
  simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.zeroExtend]

private theorem zero_width_byte (v : BitVec 8) :
    Value.zext .b (v.zeroExtend 64) = v.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Value.zext, Value.trunc, BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth]
  change (v.toNat % 2 ^ 64) &&& (2 ^ 8 - 1) = v.toNat % 2 ^ 64
  have vBound := v.isLt
  rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64), Nat.and_two_pow_sub_one_of_lt_two_pow vBound]

theorem movzx_byte_effect (s : Cpu) (r : GPR) (off : Val) (len : Nat) (running : s.ms = none) :
    step ⟨.movx .zero .d .b r (.mem {base := some .rsi, disp := off}), len⟩ s =
      { s with
        regs := s.regs.set r ((s.mem.read (s.regs.rsi + off)).zeroExtend 64)
        rip := s.rip + BitVec.ofNat 64 len } := by
  rw [step_movx_memsrc .zero .d .b _ _ running rfl]
  have target : (Ea.addr {base := some .rsi, disp := off} s (s.rip + BitVec.ofNat 64 len)) =
      s.regs.rsi + off := by
    simp [Ea.addr, Ea.offset, Regs.get]
  simp only [target, Cpu.readMem, binary_read_byte, zero_width_byte, Value.writeView, low32, octet_view]
  simp [BitVec.zeroExtend]

private theorem simple_cmp {base stop : Val} {s : Cpu}
    (i j yes no : Site) (live : Live base stop s) (pc : s.rip = pcAt base i) (delta : Val)
    (goNext : offsets[i.val]! + (instructionAt i).len = offsets[j.val]!)
    (goYes : offsets[j.val]! + (instructionAt j).len + delta.toNat = offsets[yes.val]!)
    (goNo : offsets[j.val]! + (instructionAt j).len = offsets[no.val]!)
    (r : GPR) (actual expected : BitVec 8) (sense selected : Bool)
    (compare : instructionAt i = ⟨.bin .cmp .d (.reg r) (.imm (expected.zeroExtend 64)), (instructionAt i).len⟩)
    (jump : instructionAt j = ⟨.jcc (testZF sense) delta, (instructionAt j).len⟩)
    (known : s.regs.get r = actual.zeroExtend 64)
    (decision : ((actual == expected) == sense) = selected) :
    let m := dNext s r (expected.zeroExtend 64) (pcAt base (if selected then yes else no))
    Segment base stop s m [observe s (instructionAt i),
      observe (cmpMid s (dFlags s r (expected.zeroExtend 64)) (instructionAt i).len) (instructionAt j)] [i, j] :=
  testD i j yes no live pc delta goNext goYes goNo r _ sense selected compare jump
    ((octet_decision s r actual expected known sense).trans decision)

private theorem result_if_octet {base stop : Val} {s : Cpu}
    (i j no : Site) (live : Live base stop s) (pc : s.rip = pcAt base i) (delta : Val)
    (goNext : offsets[i.val]! + (instructionAt i).len = offsets[j.val]!)
    (goYes : offsets[j.val]! + (instructionAt j).len + delta.toNat = offsets[(51 : Site).val]!)
    (goNo : offsets[j.val]! + (instructionAt j).len = offsets[no.val]!)
    (r : GPR) (actual expected : BitVec 8)
    (compare : instructionAt i = ⟨.bin .cmp .d (.reg r) (.imm (expected.zeroExtend 64)), (instructionAt i).len⟩)
    (jump : instructionAt j = ⟨.jcc .e delta, (instructionAt j).len⟩)
    (known : s.regs.get r = actual.zeroExtend 64) (link : continuation s = stop)
    (budget : Nat) (enough : 2 ≤ budget) (failureSlots : List Site)
    (failure : ∀ q : Cpu, Live base stop q → q.rip = pcAt base no →
      continuation q = stop → tailAt base stop q false budget failureSlots) :
    tailAt base stop s (actual == expected) (2 + budget)
      ([i, j] ++ if actual == expected then [51, 52] else failureSlots) := by
  by_cases matched : actual = expected
  · have taken := simple_cmp i j 51 no live pc delta goNext goYes goNo r actual expected true true
      compare jump known (by simp [matched])
    have done := return_one (live.keep taken.keep) rfl link
    have all := (done.prepend taken rfl).weaken (by change 4 ≤ 2 + budget; omega)
    have noReads : ([observe s (instructionAt i),
        observe (cmpMid s (dFlags s r (expected.zeroExtend 64)) (instructionAt i).len)
          (instructionAt j)]).filterMap Observation.read = [] := by rw [compare, jump]; rfl
    simpa only [noReads, List.nil_append, matched, BEq.rfl, if_true] using all
  · have notTaken := simple_cmp i j 51 no live pc delta goNext goYes goNo r actual expected true false
      compare jump known (by simp [matched])
    have done := failure _ (live.keep notTaken.keep) rfl link
    have outcome : (actual == expected) = false := by simpa using matched
    rw [outcome]
    have noReads : ([observe s (instructionAt i),
        observe (cmpMid s (dFlags s r (expected.zeroExtend 64)) (instructionAt i).len)
          (instructionAt j)]).filterMap Observation.read = [] := by rw [compare, jump]; rfl
    simpa only [noReads, List.nil_append, if_false] using done.prepend notTaken rfl

private theorem jump_zero {base stop : Val} {s : Cpu} (i : Site) (offset : Val)
    (live : Live base stop s) (pc : s.rip = pcAt base i)
    (jump : instructionAt i = ⟨.jmp (.rel offset), (instructionAt i).len⟩)
    (target : offsets[i.val]! + (instructionAt i).len + offset.toNat = offsets[(49 : Site).val]!)
    (link : continuation s = stop) : tailAt base stop s false 3 [i, 49, 50] := by
  have steps := jumpAt i 49 live pc jump target
  have returned := (return_zero (live.keep steps.keep) rfl link).prepend steps rfl
  have noReads : ([observe s (instructionAt i)]).filterMap Observation.read = [] := by rw [jump]; rfl
  simpa only [noReads, List.nil_append] using returned

private theorem v4_169 {base stop : Val} {s : Cpu} (a b : BitVec 8)
    (live : Live base stop s) (pc : s.rip = pcAt base 45)
    (first : s.regs.rax = a.zeroExtend 64) (second : s.regs.rcx = b.zeroExtend 64)
    (link : continuation s = stop) :
    tailAt base stop s (if a = 169#8 then b == 254#8 else false) 6
      (v4Test169 a b).slots := by
  by_cases matched : a = 169#8
  · have compare := simple_cmp 45 46 49 47 live pc 8 rfl rfl rfl .rax a 169 false false rfl rfl first
      (by simp [matched])
    have result := result_if_octet 47 48 49 (live.keep compare.keep) rfl 3 rfl rfl rfl .rcx b 254 rfl rfl
      second link 2 (by decide) [49, 50] (fun _ l loc ret => return_zero l loc ret)
    simpa only [v4Test169, Plan.prepend, planResult, beq_iff_eq, if_pos matched] using result.prepend compare rfl
  · have compare := simple_cmp 45 46 49 47 live pc 8 rfl rfl rfl .rax a 169 false true rfl rfl first
      (by simp [matched])
    have result := return_zero (live.keep compare.keep) rfl link
    simpa only [v4Test169, Plan.prepend, planResult, beq_iff_eq, if_neg matched] using (result.prepend compare rfl).weaken (by change 4 ≤ 6; decide)

private theorem v4_192 {base stop : Val} {s : Cpu} (a b : BitVec 8)
    (live : Live base stop s) (pc : s.rip = pcAt base 40)
    (first : s.regs.rax = a.zeroExtend 64) (second : s.regs.rcx = b.zeroExtend 64)
    (link : continuation s = stop) :
    tailAt base stop s (if a = 192#8 then b == 168#8 else if a = 169#8 then b == 254#8 else false) 8
      (v4Test192 a b).slots := by
  by_cases matched : a = 192#8
  · have compare := simple_cmp 40 41 45 42 live pc 10 rfl rfl rfl .rax a 192 false false rfl rfl first
      (by simp [matched])
    have result := result_if_octet 42 43 44 (live.keep compare.keep) rfl 20 rfl rfl rfl .rcx b 168 rfl rfl
      second link 3 (by decide) [44, 49, 50] (fun _ l loc ret => jump_zero 44 15 l loc rfl rfl ret)
    simpa only [v4Test192, Plan.prepend, planResult, beq_iff_eq, if_pos matched] using (result.prepend compare rfl).weaken (by change 7 ≤ 8; decide)
  · have compare := simple_cmp 40 41 45 42 live pc 10 rfl rfl rfl .rax a 192 false true rfl rfl first
      (by simp [matched])
    have result := v4_169 a b (live.keep compare.keep) rfl first second link
    simpa only [v4Test192, Plan.prepend, planResult, beq_iff_eq, if_neg matched] using result.prepend compare rfl

def maskedD (s : Cpu) (r : GPR) (imm : Val) (len : Nat) : Cpu :=
  let value := Value.trunc .d ((s.getReg .d r) &&& Value.trunc .d imm)
  {s with
    regs := s.regs.set r (Value.writeView .d (s.regs.get r) value)
    flags := Flags.logic .d value (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := s.rip + BitVec.ofNat 64 len }

theorem and_effect (s : Cpu) (r : GPR) (imm : Val) (len : Nat) (running : s.ms = none) :
    step ⟨.bin .and .d (.reg r) (.imm imm), len⟩ s = maskedD s r imm len := by
  simp [step, running, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, maskedD]

private theorem truncD_byte (byte : BitVec 8) : Value.trunc .d (byte.zeroExtend 64) = byte.zeroExtend 64 := by
  rw [low32, octet_view]
  simp [BitVec.zeroExtend]

theorem and_rcx_octet (s : Cpu) (byte mask : BitVec 8) (len : Nat) (read : s.regs.rcx = byte.zeroExtend 64) :
    (maskedD s .rcx (mask.zeroExtend 64) len).regs.rcx = (byte &&& mask).zeroExtend 64 := by
  change Value.trunc .d (Value.trunc .d (Value.trunc .d s.regs.rcx &&& Value.trunc .d (mask.zeroExtend 64))) = _
  rw [read, truncD_byte, truncD_byte]
  simp only [BitVec.zeroExtend, ← BitVec.setWidth_and]
  rw [show (byte &&& mask).setWidth 64 = (byte &&& mask).zeroExtend 64 from rfl]
  rw [truncD_byte, truncD_byte]

private theorem v4_172 {base stop : Val} {s : Cpu} (a b : BitVec 8)
    (live : Live base stop s) (pc : s.rip = pcAt base 34)
    (first : s.regs.rax = a.zeroExtend 64) (second : s.regs.rcx = b.zeroExtend 64)
    (link : continuation s = stop) :
    tailAt base stop s (if a = 172#8 then b &&& 0xf0#8 == 0x10#8 else
      if a = 192#8 then b == 168#8 else if a = 169#8 then b == 254#8 else false) 10
      (v4Test172 a b).slots := by
  by_cases matched : a = 172#8
  · have compare := simple_cmp 34 35 40 36 live pc 13 rfl rfl rfl .rax a 172 false false rfl rfl first
      (by simp [matched])
    let next := dNext s .rax ((172#8).zeroExtend 64) (pcAt base 36)
    let filtered := maskedD next .rcx (0xf0#64) 6
    have andStep := onSite 36 (live.keep compare.keep) rfl
      (and_effect next .rcx (0xf0#64) 6 (live.keep compare.keep).running)
      (show kept filtered = kept next from rfl)
    have filteredPC : filtered.rip = pcAt base 37 := by
      change pcAt base 36 + 6#64 = _
      change base + 126#64 + 6#64 = base + 132#64
      rw [BitVec.add_assoc]
      rfl
    have masked : filtered.regs.rcx = (b &&& 0xf0#8).zeroExtend 64 :=
      and_rcx_octet next b 0xf0 6 second
    have result := result_if_octet 37 38 39 ((live.keep compare.keep).keep andStep.keep) filteredPC 37
      rfl rfl rfl .rcx (b &&& 0xf0#8) 16 rfl rfl masked link 3 (by decide) [39, 49, 50]
      (fun _ l loc ret => jump_zero 39 32 l loc rfl rfl ret)
    simpa only [v4Test172, Plan.prepend, planResult, beq_iff_eq, if_pos matched] using ((result.prepend andStep rfl).prepend compare rfl).weaken
      (by change 8 ≤ 10; decide)
  · have compare := simple_cmp 34 35 40 36 live pc 13 rfl rfl rfl .rax a 172 false true rfl rfl first
      (by simp [matched])
    have result := v4_192 a b (live.keep compare.keep) rfl first second link
    simpa only [v4Test172, Plan.prepend, planResult, beq_iff_eq, if_neg matched] using result.prepend compare rfl

private theorem v4_10 {base stop : Val} {s : Cpu} (a b : BitVec 8)
    (live : Live base stop s) (pc : s.rip = pcAt base 32)
    (first : s.regs.rax = a.zeroExtend 64) (second : s.regs.rcx = b.zeroExtend 64)
    (link : continuation s = stop) :
    tailAt base stop s (if a = 10#8 then true else if a = 172#8 then b &&& 0xf0#8 == 0x10#8 else
      if a = 192#8 then b == 168#8 else if a = 169#8 then b == 254#8 else false) 12
      (v4Test10 a b).slots := by
  by_cases matched : a = 10#8
  · have compare := simple_cmp 32 33 51 34 live pc 55 rfl rfl rfl .rax a 10 true true rfl rfl first
      (by simp [matched])
    have result := return_one (live.keep compare.keep) rfl link
    simpa only [v4Test10, Plan.prepend, planResult, beq_iff_eq, if_pos matched] using (result.prepend compare rfl).weaken (by change 4 ≤ 12; decide)
  · have compare := simple_cmp 32 33 51 34 live pc 55 rfl rfl rfl .rax a 10 true false rfl rfl first
      (by simp [matched])
    have result := v4_172 a b (live.keep compare.keep) rfl first second link
    simpa only [v4Test10, Plan.prepend, planResult, beq_iff_eq, if_neg matched] using result.prepend compare rfl

private theorem v4_127 {base stop : Val} {s : Cpu} (a b : BitVec 8)
    (live : Live base stop s) (pc : s.rip = pcAt base 30)
    (first : s.regs.rax = a.zeroExtend 64) (second : s.regs.rcx = b.zeroExtend 64)
    (link : continuation s = stop) : tailAt base stop s (ipv4Branches a b) 14
      (v4Test127 a b).slots := by
  by_cases matched : a = 127#8
  · have compare := simple_cmp 30 31 51 32 live pc 60 rfl rfl rfl .rax a 127 true true rfl rfl first
      (by simp [matched])
    have result := return_one (live.keep compare.keep) rfl link
    simpa only [v4Test127, Plan.prepend, planResult, beq_iff_eq, ipv4Branches, if_pos matched] using (result.prepend compare rfl).weaken (by change 4 ≤ 14; decide)
  · have compare := simple_cmp 30 31 51 32 live pc 60 rfl rfl rfl .rax a 127 true false rfl rfl first
      (by simp [matched])
    have result := v4_10 a b (live.keep compare.keep) rfl first second link
    simpa only [v4Test127, Plan.prepend, planResult, beq_iff_eq, ipv4Branches, if_neg matched] using result.prepend compare rfl

theorem v4_body {base stop : Val} {s : Cpu} (live : Live base stop s)
    (pc : s.rip = pcAt base 28) (link : continuation s = stop) :
    tailAt base stop s (ipv4Branches (s.mem.read s.regs.rsi) (s.mem.read (s.regs.rsi + 1))) 16
      (v4Plan (s.mem.read s.regs.rsi) (s.mem.read (s.regs.rsi + 1))).slots (v4Reads s.regs.rsi) := by
  let a := s.mem.read s.regs.rsi
  let b := s.mem.read (s.regs.rsi + 1)
  let mid : Cpu := {s with regs := {s.regs with rax := a.zeroExtend 64}, rip := s.rip + 3#64}
  have firstEffect : step (instructionAt 28) s = mid := by
    have native := movzx_byte_effect s .rax 0 3 live.running
    change step (instructionAt 28) s =
      {s with regs := s.regs.set .rax ((s.mem.read (s.regs.rsi + 0)).zeroExtend 64), rip := s.rip + 3#64} at native
    simpa using native
  have first := onSite 28 live pc firstEffect (show kept mid = kept s from rfl)
  have midPC : mid.rip = pcAt base 29 := by
    change s.rip + 3#64 = _
    rw [pc]
    change base + 102#64 + 3#64 = base + 105#64
    rw [BitVec.add_assoc]
    rfl
  let done : Cpu := {mid with regs := {mid.regs with rcx := b.zeroExtend 64}, rip := mid.rip + 4#64}
  have secondEffect : step (instructionAt 29) mid = done :=
    movzx_byte_effect mid .rcx 1 4 (live.keep first.keep).running
  have second := onSite 29 (live.keep first.keep) midPC secondEffect (show kept done = kept mid from rfl)
  have donePC : done.rip = pcAt base 30 := by
    change mid.rip + 4#64 = _
    rw [midPC]
    change base + 105#64 + 4#64 = base + 109#64
    rw [BitVec.add_assoc]
    rfl
  have reads := first.trans second
  have order : ([observe s (instructionAt 28)] ++ [observe mid (instructionAt 29)]).filterMap
      Observation.read = v4Reads s.regs.rsi := by
    change [(s.regs.rsi + (0 : Val) + (0 : Val), 1), (s.regs.rsi + (0 : Val) + 1, 1)] = _
    simp only [val_add_zero, v4Reads]
  exact (v4_127 a b (live.keep reads.keep) donePC rfl rfl link).prepend_exact reads rfl order

private theorem v6_link {base stop : Val} {s : Cpu}
    (live : Live base stop s) (pc : s.rip = pcAt base 23) (link : continuation s = stop) :
    tailAt base stop s (s.mem.read (s.regs.rsi + 1) &&& 0xc0#8 == 0x80#8) 7
      (v6LinkLocal (s.mem.read (s.regs.rsi + 1))).slots [(s.regs.rsi + 1, 1)] := by
  let byte := s.mem.read (s.regs.rsi + 1)
  let mid : Cpu := {s with regs := {s.regs with rcx := byte.zeroExtend 64}, rip := s.rip + 4#64}
  have loaded := onSite 23 live pc (movzx_byte_effect s .rcx 1 4 live.running) (show kept mid = kept s from rfl)
  have midPC : mid.rip = pcAt base 24 := by
    change s.rip + 4#64 = _
    rw [pc]
    change base + 82#64 + 4#64 = base + 86#64
    rw [BitVec.add_assoc]
    rfl
  let filtered := maskedD mid .rcx 0xc0#64 6
  have filter := onSite 24 (live.keep loaded.keep) midPC
    (and_effect mid .rcx 0xc0#64 6 (live.keep loaded.keep).running) (show kept filtered = kept mid from rfl)
  have filteredPC : filtered.rip = pcAt base 25 := by
    change mid.rip + 6#64 = _
    rw [midPC]
    change base + 86#64 + 6#64 = base + 92#64
    rw [BitVec.add_assoc]
    rfl
  have raw : filtered.regs.rcx = (byte &&& 0xc0#8).zeroExtend 64 := and_rcx_octet mid byte 0xc0 6 rfl
  have before := loaded.trans filter
  have result := result_if_octet 25 26 27 (live.keep before.keep) filteredPC 74
    rfl rfl rfl .rcx (byte &&& 0xc0#8) 0x80 rfl rfl raw link 3 (by decide) [27, 49, 50]
    (fun _ l loc target => jump_zero 27 69 l loc rfl rfl target)
  have order : ([observe s (instructionAt 23)] ++ [observe mid (instructionAt 24)]).filterMap
      Observation.read = [(s.regs.rsi + 1, 1)] := by
    change [(s.regs.rsi + (0 : Val) + 1, 1)] = _
    rw [val_add_zero]
  exact result.prepend_exact before rfl order

private theorem v6_fe {base stop : Val} {s : Cpu} (first : BitVec 8)
    (live : Live base stop s) (pc : s.rip = pcAt base 21)
    (octet : s.regs.rax = first.zeroExtend 64) (link : continuation s = stop) :
    tailAt base stop s (if first = 254#8 then
      s.mem.read (s.regs.rsi + 1) &&& 0xc0#8 == 0x80#8 else false) 9
      (v6TestFe first (s.mem.read (s.regs.rsi + 1))).slots (v6LinkLocalReads s.regs.rsi first) := by
  by_cases matched : first = 254#8
  · have check := simple_cmp 21 22 49 23 live pc 89 rfl rfl rfl .rax first 254 false false rfl rfl octet
      (by simp [matched])
    have body := v6_link (live.keep check.keep) rfl link
    simpa only [v6TestFe, v6LinkLocalReads, Plan.prepend, planResult, beq_iff_eq, if_pos matched] using body.prepend check rfl
  · have check := simple_cmp 21 22 49 23 live pc 89 rfl rfl rfl .rax first 254 false true rfl rfl octet
      (by simp [matched])
    have body := return_zero (live.keep check.keep) rfl link
    simpa only [v6TestFe, v6LinkLocalReads, Plan.prepend, planResult, beq_iff_eq, if_neg matched] using (body.prepend check rfl).weaken (by change 4 ≤ 9; decide)

theorem v6_nonzero {base stop : Val} {s : Cpu}
    (live : Live base stop s) (pc : s.rip = pcAt base 16) (link : continuation s = stop) :
    let a := s.mem.read s.regs.rsi
    tailAt base stop s (if a &&& 0xfe#8 = 0xfc#8 then true else if a = 254#8 then
      s.mem.read (s.regs.rsi + 1) &&& 0xc0#8 == 0x80#8 else false) 14
      (v6Nonzero a (s.mem.read (s.regs.rsi + 1))).slots (v6NonzeroReads s.regs.rsi a) := by
  let a := s.mem.read s.regs.rsi
  let mid : Cpu := {s with regs := {s.regs with rax := a.zeroExtend 64}, rip := s.rip + 3#64}
  have readFirst : step (instructionAt 16) s = mid := by
    have op := movzx_byte_effect s .rax 0 3 live.running
    change step (instructionAt 16) s =
      {s with regs := s.regs.set .rax ((s.mem.read (s.regs.rsi + 0)).zeroExtend 64), rip := s.rip + 3#64} at op
    simpa using op
  have read := onSite 16 live pc readFirst (show kept mid = kept s from rfl)
  have midPC : mid.rip = pcAt base 17 := by
    change s.rip + 3#64 = _
    rw [pc]
    change base + 56#64 + 3#64 = base + 59#64
    rw [BitVec.add_assoc]
    rfl
  let copied : Cpu := {mid with regs := {mid.regs with rcx := a.zeroExtend 64}, rip := mid.rip + 2#64}
  have copyEffect : step (instructionAt 17) mid = copied := by
    have copiedReg := step_mov_reg_reg (s := mid) (len := 2) .d .rcx .rax (live.keep read.keep).running
    change step (instructionAt 17) mid =
      {mid with regs := mid.regs.set .rcx (Value.trunc .d (Value.trunc .d (a.zeroExtend 64))), rip := mid.rip + 2#64}
      at copiedReg
    rw [truncD_byte, truncD_byte] at copiedReg
    exact copiedReg
  have copy := onSite 17 (live.keep read.keep) midPC copyEffect (show kept copied = kept mid from rfl)
  have copiedPC : copied.rip = pcAt base 18 := by
    change mid.rip + 2#64 = _
    rw [midPC]
    change base + 59#64 + 2#64 = base + 61#64
    rw [BitVec.add_assoc]
    rfl
  let filtered := maskedD copied .rcx 0xfe#64 6
  have mask := onSite 18 ((live.keep read.keep).keep copy.keep) copiedPC
    (and_effect copied .rcx 0xfe#64 6 ((live.keep read.keep).keep copy.keep).running)
    (show kept filtered = kept copied from rfl)
  have filteredPC : filtered.rip = pcAt base 19 := by
    change copied.rip + 6#64 = _
    rw [copiedPC]
    change base + 61#64 + 6#64 = base + 67#64
    rw [BitVec.add_assoc]
    rfl
  have word : filtered.regs.rcx = (a &&& 0xfe#8).zeroExtend 64 := and_rcx_octet copied a 0xfe 6 rfl
  have before := read.trans (copy.trans mask)
  have ready := live.keep before.keep
  have order : ([observe s (instructionAt 16)] ++
      ([observe mid (instructionAt 17)] ++ [observe copied (instructionAt 18)])).filterMap
      Observation.read = [(s.regs.rsi, 1)] := by
    change [(s.regs.rsi + (0 : Val) + (0 : Val), 1)] = _
    simp only [val_add_zero]
  change tailAt base stop s (if a &&& 0xfe#8 = 0xfc#8 then true else if a = 254#8 then
      s.mem.read (s.regs.rsi + 1) &&& 0xc0#8 == 0x80#8 else false) 14
      (v6Nonzero a (s.mem.read (s.regs.rsi + 1))).slots (v6NonzeroReads s.regs.rsi a)
  by_cases ula : a &&& 0xfe#8 = 0xfc#8
  · have cmp := simple_cmp 19 20 51 21 ready filteredPC 99 rfl rfl rfl .rcx (a &&& 0xfe#8) 252 true true
      rfl rfl word (by simp [ula])
    have result := return_one (ready.keep cmp.keep) rfl link
    simpa only [v6Nonzero, v6NonzeroReads, Plan.prepend, planResult, if_pos ula, if_true, order, List.append_nil] using ((result.prepend cmp rfl).prepend_exact before rfl order).weaken (by change 7 ≤ 14; decide)
  · have cmp := simple_cmp 19 20 51 21 ready filteredPC 99 rfl rfl rfl .rcx (a &&& 0xfe#8) 252 true false
      rfl rfl word (by simp [ula])
    have result := v6_fe a (ready.keep cmp.keep) rfl rfl link
    simpa only [v6Nonzero, v6NonzeroReads, Plan.prepend, planResult, if_neg ula, order] using (result.prepend cmp rfl).prepend_exact before rfl order

end Discv5.IPLAN.X86_64
