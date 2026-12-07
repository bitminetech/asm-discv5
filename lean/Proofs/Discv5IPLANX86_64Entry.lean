import Proofs.Discv5IPLANX86_64Run

namespace Discv5.IPLAN.X86_64
open X86

set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

private theorem nextAddress {base : Val} {s : Cpu} (i j : Site) (h : s.rip = pcAt base i)
    (next : offsets[i.val]! + (instructionAt i).len = offsets[j.val]!) :
    s.rip + BitVec.ofNat 64 (instructionAt i).len = pcAt base j := by
  unfold pcAt at h ⊢
  rw [h, BitVec.add_assoc, ← BitVec.ofNat_add, next]

private theorem wordView (v : Val) : Value.trunc .q v = v := by
  rw [Value.trunc, show Size.mask .q = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]

private theorem addrOffset (s : Cpu) (reg : GPR) (off pc : Val) :
    ({base := some reg, disp := off} : Ea).offset s pc = s.regs.get reg + off := by
  change s.regs.get reg + (0#64) + off = _
  rw [BitVec.add_zero]

private theorem memOffset (s : Cpu) (reg : GPR) (off pc : Val) :
    ({base := some reg, disp := off} : Ea).addr s pc = s.regs.get reg + off :=
  addrOffset s reg off pc

private theorem bEqTrue (b : Bool) : (b == true) = b := by cases b <;> rfl

private theorem branchAt {base stop : Val} {s : Cpu} (i yes no : Site) (live : Live base stop s)
    (pc : s.rip = pcAt base i) (cc : Cc) (delta : Val)
    (ins : instructionAt i = ⟨.jcc cc delta, (instructionAt i).len⟩)
    (yesAt : offsets[i.val]! + (instructionAt i).len + delta.toNat = offsets[yes.val]!)
    (noAt : offsets[i.val]! + (instructionAt i).len = offsets[no.val]!)
    (selected : Bool) (pick : cc.eval s.flags = selected) :
    Segment base stop s {s with rip := pcAt base (if selected then yes else no)} [observe s (instructionAt i)] [i] := by
  have take : s.rip + BitVec.ofNat 64 (instructionAt i).len + delta = pcAt base yes := by
    unfold pcAt at pc ⊢
    rw [pc]
    have displacement : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 (instructionAt i).len + delta =
        BitVec.ofNat 64 offsets[yes.val]! := by
      rw [← BitVec.ofNat_add, (show delta = BitVec.ofNat 64 delta.toNat by simp), ← BitVec.ofNat_add, yesAt]
    simpa only [BitVec.add_assoc] using congrArg (fun d => base + d) displacement
  have jump : step (instructionAt i) s = {s with rip := pcAt base (if selected then yes else no)} := by
    have canonicalTaken (_ : cc.eval s.flags = true) : canonical
        (s.rip + BitVec.ofNat 64 (instructionAt i).len + delta) := by
      rw [take]
      exact live.executablePC yes
    conv => lhs; rw [ins]
    rw [step_jcc _ _ live.running canonicalTaken, take, nextAddress i no pc noAt, pick]
    cases selected <;> rfl
  exact onSite i live pc jump rfl

private theorem familyHead {base stop : Val} {s : Cpu}
    (live : Live base stop s) (pc : s.rip = pcAt base 0) (ipv4 : Bool)
    (selected : (s.mem.readSize .q (s.regs.rdi + 8) == 4) = ipv4) :
    ∃ t trace, Segment base stop s t trace [0, 1, 2] ∧ trace.length = 3 ∧
      trace.filterMap Observation.read = [(s.regs.rdi + 8, 8)] ∧ t.rip = pcAt base (if ipv4 then 28 else 3) ∧ t.regs.rsi = s.regs.rdi + 16 ∧
      t.mem = s.mem ∧ continuation t = continuation s ∧ t.regs.rsp = s.regs.rsp := by
  let m : Cpu := {s with regs := {s.regs with rsi := s.regs.rdi + 16}, rip := s.rip + 4}
  have firstEffect : step (instructionAt 0) s = m := by
    rw [show instructionAt 0 = ⟨.lea .q .rsi {base := some .rdi, disp := 16}, 4⟩ from rfl]
    have instr := step_lea (s := s) (len := 4) .q .rsi {base := some .rdi, disp := 16} live.running rfl
    simpa only [Value.writeView, wordView, addrOffset, Regs.get, Regs.set, BitVec.add_zero, m] using instr
  have first := onSite 0 live pc firstEffect (show kept m = kept s from rfl)
  have firstPC : m.rip = pcAt base 1 := nextAddress 0 1 pc rfl
  let flags := Flags.sub .q (s.mem.readSize .q (s.regs.rdi + 8)) 4 s.flags
  have cmpEffect : step (instructionAt 1) m = cmpMid m flags 5 := by
    rw [show instructionAt 1 = ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 8}) (.imm 4), 5⟩ from rfl]
    have instr := step_cmp_mem_imm (s := m) (len := 5) .q {base := some .rdi, disp := 8} 4
      (live.keep first.keep).running rfl
    rw [memOffset, wordView] at instr
    exact instr
  have both := branchPair 1 2 28 3 (live.keep first.keep) firstPC 91 rfl rfl rfl true flags rfl cmpEffect rfl
  have matchFamily : (flags.zf == true) = ipv4 := by
    simp only [bEqTrue]
    rw [show flags.zf = (s.mem.readSize .q (s.regs.rdi + 8) == 4) from sub_zf_q _ _ _, selected]
  change Segment base stop m (cmpFinal m flags (pcAt base (if flags.zf == true then 28 else 3))) _ _ at both
  rw [matchFamily] at both
  refine ⟨_, _, first.trans both, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  change [(s.regs.rdi + (0 : Val) + 8, 8)] = _
  rw [val_add_zero]

private theorem mappedTail {base stop : Val} {s : Cpu}
    (live : Live base stop s) (pc : s.rip = pcAt base 11) (link : continuation s = stop) :
    tailAt base stop s (if s.regs.rdx.truncate 32 = 0xffff0000#32 then
      ipv4Branches (s.mem.read (s.regs.rsi + 12)) (s.mem.read (s.regs.rsi + 12 + 1)) else false) 21
      (if s.regs.rdx.truncate 32 = 0xffff0000#32 then
        (v4Plan (s.mem.read (s.regs.rsi + 12)) (s.mem.read (s.regs.rsi + 12 + 1))).prepend [11, 12, 13, 14, 15]
      else planResult [11, 12, 13] false).slots
      (if s.regs.rdx.truncate 32 = 0xffff0000#32 then v4Reads (s.regs.rsi + 12) else []) := by
  let m : Cpu := {s with regs := {s.regs with rax := Value.trunc .d s.regs.rdx}, rip := s.rip + 2}
  have copyEffect : step (instructionAt 11) s = m := by
    have copied := step_mov_reg_reg (s := s) (len := 2) .d .rax .rdx live.running
    change step (instructionAt 11) s =
      {s with regs := s.regs.set .rax (Value.trunc .d (Value.trunc .d s.regs.rdx)), rip := s.rip + 2} at copied
    simpa [Value.trunc, BitVec.and_assoc] using copied
  have beforeCopy := onSite 11 live pc copyEffect (show kept m = kept s from rfl)
  have ready := live.keep beforeCopy.keep
  have mp : m.rip = pcAt base 12 := nextAddress 11 12 pc rfl
  have rax : m.regs.rax.truncate 32 = s.regs.rdx.truncate 32 := by
    change (Value.trunc .d s.regs.rdx).truncate 32 = _
    simp [low32, BitVec.zeroExtend, BitVec.truncate]
  by_cases mapped : s.regs.rdx.truncate 32 = 0xffff0000#32
  · have cmp := testD 12 13 49 14 ready mp 121 rfl rfl rfl .rax 0xffff0000 false false
      rfl rfl (by change ((m.regs.rax.truncate 32 == 0xffff0000#32) == false) = false; simp [rax, mapped])
    let n := dNext m .rax 0xffff0000 (pcAt base 14)
    let add : Cpu := {n with
      regs := {n.regs with rsi := n.regs.rsi + 12}
      flags := Flags.add .q n.regs.rsi 12 n.flags
      rip := n.rip + 4}
    have added : step (instructionAt 14) n = add := by
      have ins : instructionAt 14 = ⟨.bin .add .q (.reg .rsi) (.imm 12), 4⟩ := rfl
      have nRunning : n.ms = none := live.running
      rw [ins]
      simp [step, nRunning, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
        Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.stopped, wellFormed2, Operand.isMem, Value.writeView, wordView, Flags.addResult, add, Regs.set, Regs.get]
    have advancing := onSite 14 (ready.keep cmp.keep) (show n.rip = pcAt base 14 from rfl)
      added (show kept add = kept n from rfl)
    have jump := jumpAt 15 28 ((ready.keep cmp.keep).keep advancing.keep)
      (nextAddress 14 15 (show n.rip = pcAt base 14 from rfl) rfl) rfl (by decide)
    have before := beforeCopy.trans (cmp.trans (advancing.trans jump))
    have tail := v4_body (live.keep before.keep) rfl link
    simpa only [if_pos mapped, Plan.prepend] using (tail.prepend before rfl).weaken (by change 21 ≤ 21; decide)
  · have cmp := testD 12 13 49 14 ready mp 121 rfl rfl rfl .rax 0xffff0000 false true
      rfl rfl (by change ((m.regs.rax.truncate 32 == 0xffff0000#32) == false) = true; simp [rax, mapped])
    have before := beforeCopy.trans cmp
    have tail := return_zero (live.keep before.keep) rfl link
    simpa only [if_neg mapped, planResult] using (tail.prepend before rfl).weaken (by change 5 ≤ 21; decide)

private theorem zeroFirstWord {base stop : Val} {s : Cpu}
    (live : Live base stop s) (pc : s.rip = pcAt base 7) (link : continuation s = stop) :
    tailAt base stop s (if s.regs.rdx = 0x0100000000000000#64 then true else
      if s.regs.rdx.truncate 32 = 0xffff0000#32 then
        ipv4Branches (s.mem.read (s.regs.rsi + 12)) (s.mem.read (s.regs.rsi + 12 + 1)) else false) 25
      (if s.regs.rdx = 0x0100000000000000#64 then planResult [7, 8, 9, 10] true
      else (if s.regs.rdx.truncate 32 = 0xffff0000#32 then
        (v4Plan (s.mem.read (s.regs.rsi + 12)) (s.mem.read (s.regs.rsi + 12 + 1))).prepend [11, 12, 13, 14, 15]
      else planResult [11, 12, 13] false).prepend [7, 8, 9, 10]).slots
      (if s.regs.rdx = 0x0100000000000000#64 then []
      else if s.regs.rdx.truncate 32 = 0xffff0000#32 then v4Reads (s.regs.rsi + 12) else []) := by
  let m : Cpu := {s with regs := {s.regs with rax := 1}, rip := s.rip + 5}
  have movEffect : step (instructionAt 7) s = m :=
    step_mov_reg_imm (s := s) (len := 5) .d .rax 1 live.running
  have mov := onSite 7 live pc movEffect (show kept m = kept s from rfl)
  have ml := live.keep mov.keep
  have mp : m.rip = pcAt base 8 := nextAddress 7 8 pc rfl
  let n : Cpu := step (instructionAt 8) m
  have shift : n = {
      m with
      regs := {m.regs with rax := 0x0100000000000000}
      flags := Flags.shiftFlags .shl .q 1 0x0100000000000000 56
        (m.oracle.bits m.oracle.cursor) (m.oracle.bits (m.oracle.cursor + 1))
        (m.oracle.bits (m.oracle.cursor + 1 + 1)) m.flags
      oracle := {m.oracle with cursor := m.oracle.cursor + 1 + 1 + 1}
      rip := m.rip + 4 } := by
    have ins : instructionAt 8 = ⟨.shift .shl .q (.reg .rax) (.imm8 56), 4⟩ := rfl
    simp [n, ins, step, live.running, Op.lockIllegal, Flags.shiftCount, Cpu.readOperand, Cpu.writeOperand,
      Cpu.undefBit, Oracle.draw, Cpu.stopped, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.writeView, wordView, Regs.get, Regs.set, m] <;> rfl
  have sh := onSite 8 ml mp (show step (instructionAt 8) m = n from rfl)
    (show kept n = kept m by rw [shift]; rfl)
  have np : n.rip = pcAt base 9 := by
    rw [shift]
    exact nextAddress 8 9 mp rfl
  let flags := Flags.sub .q s.regs.rdx 0x0100000000000000 n.flags
  have cmpEffect : step (instructionAt 9) n = cmpMid n flags 3 := by
    have ins : instructionAt 9 = ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩ := rfl
    rw [ins, step_cmp_reg_reg _ _ _ (ml.keep sh.keep).running]
    simp [flags, cmpMid, setFlagPC, Cpu.getReg, wordView, shift, m, Regs.get]
  have cmp := branchPair 9 10 51 11 (ml.keep sh.keep) np 133 rfl rfl rfl true flags rfl cmpEffect rfl
  have decision : (flags.zf == true) = (s.regs.rdx == 0x0100000000000000#64) := by
    simp only [bEqTrue]
    exact sub_zf_q _ _ _
  change Segment base stop n (cmpFinal n flags (pcAt base (if flags.zf == true then 51 else 11))) _ _ at cmp
  rw [decision] at cmp
  by_cases localHost : s.regs.rdx = 0x0100000000000000#64
  · rw [show (s.regs.rdx == 0x0100000000000000#64) = true by simp [localHost]] at cmp
    have before := mov.trans (sh.trans cmp)
    have tail := return_one (live.keep before.keep) rfl (by simpa [cmpFinal, setFlagPC, shift, m, continuation] using link)
    simpa only [if_pos localHost, planResult] using (tail.prepend before (by simp [cmpFinal, setFlagPC, shift, m])).weaken
      (by change 6 ≤ 25; decide)
  · rw [show (s.regs.rdx == 0x0100000000000000#64) = false by simp [localHost]] at cmp
    have before := mov.trans (sh.trans cmp)
    have tail := mappedTail (live.keep before.keep) rfl (by simpa [cmpFinal, setFlagPC, shift, m, continuation] using link)
    simpa only [if_neg localHost, Plan.prepend, cmpFinal, setFlagPC, shift] using
      tail.prepend before (by simp [cmpFinal, setFlagPC, shift, m])

private theorem readN_bit (m : Mem) (a : Val) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) (word : 8 * byte + i < 64) :
    (m.readN a n).getLsbD (8 * byte + i) = (m.read (a + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing a byte with
  | zero => omega
  | succ n ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases byte with
    | zero => simp [bit, show i < 64 by omega]
    | succ byte =>
      have ge : ¬8 * (byte + 1) + i < 8 := by omega
      have sub : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
      simp only [word, decide_true, ge, decide_false, Bool.not_false, Bool.true_and, sub,
        BitVec.getLsbD_of_ge (m.read a) _ (by omega : 8 ≤ 8 * (byte + 1) + i), Bool.or_false]
      rw [ih _ _ (by omega) (by omega), BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 byte]

private theorem read_byte (m : Mem) (a : Val) (byte : Nat) (within : byte < 8) :
    (m.readSize .q a).extractLsb' (8 * byte) 8 = m.read (a + BitVec.ofNat 64 byte) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', show m.readSize .q a = m.readN a 8 from rfl, readN_bit m a 8 byte i within hi (by omega)]
  simp [hi]

private theorem truncate_extract (w : Val) : w.truncate 32 = w.extractLsb' 0 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, hi]

private theorem ipv6Tail {base stop : Val} {s : Cpu}
    (live : Live base stop s) (pc : s.rip = pcAt base 3) (link : continuation s = stop) :
    let lo := s.mem.readSize .q s.regs.rsi
    let hi := s.mem.readSize .q (s.regs.rsi + 8)
    tailAt base stop s (classifyBranches 6 ⟨lo, hi⟩) 29 (v6Plan ⟨lo, hi⟩).slots
      (v6Reads s.regs.rsi ⟨lo, hi⟩) := by
  let lo := s.mem.readSize .q s.regs.rsi
  let hi := s.mem.readSize .q (s.regs.rsi + 8)
  let m : Cpu := {s with regs := {s.regs with rcx := lo}, rip := s.rip + 3}
  have lowEffect : step (instructionAt 3) s = m := by
    rw [show instructionAt 3 = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ from rfl]
    have ins := step_mov_reg_mem (s := s) (len := 3) .q .rcx {base := some .rsi} live.running rfl
    have a : s.regs.get .rsi + (0 : Val) = s.regs.rsi := BitVec.add_zero _
    rw [memOffset, a] at ins
    exact ins
  have low := onSite 3 live pc lowEffect (show kept m = kept s from rfl)
  have mp : m.rip = pcAt base 4 := nextAddress 3 4 pc rfl
  let n : Cpu := {m with regs := {m.regs with rdx := hi}, rip := m.rip + 4}
  have highEffect : step (instructionAt 4) m = n := by
    rw [show instructionAt 4 = ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 8}), 4⟩ from rfl]
    have ins := step_mov_reg_mem (s := m) (len := 4) .q .rdx {base := some .rsi, disp := 8}
      (live.keep low.keep).running rfl
    simpa only [Value.writeView, wordView, memOffset, Regs.get, Regs.set, BitVec.add_zero, n, m, hi] using ins
  have high := onSite 4 (live.keep low.keep) mp highEffect (show kept n = kept m from rfl)
  have np : n.rip = pcAt base 5 := nextAddress 4 5 mp rfl
  let test : Cpu := {n with
    flags := Flags.logic .q lo (n.oracle.bits n.oracle.cursor) n.flags
    oracle := {n.oracle with cursor := n.oracle.cursor + 1}
    rip := n.rip + 3}
  have testEffect : step (instructionAt 5) n = test := by
    rw [show instructionAt 5 = ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ from rfl]
    have ins := step_test_reg_reg (s := n) (len := 3) .q .rcx .rcx (live.keep (low.trans high).keep).running
    simpa only [Cpu.getReg, Regs.get, wordView, BitVec.and_self, n, m, test] using ins
  have tested := onSite 5 (live.keep (low.trans high).keep) np testEffect (show kept test = kept n from rfl)
  have tp : test.rip = pcAt base 6 := nextAddress 5 6 np rfl
  have before := low.trans (high.trans tested)
  have tls := live.keep before.keep
  have zf : test.flags.zf = (lo == 0) := by
    change (Value.trunc .q lo == 0) = _
    rw [wordView]
  have first : (AddressBytes.mk lo hi).firstByte = s.mem.read s.regs.rsi := by
    simpa only [BitVec.add_zero] using read_byte s.mem s.regs.rsi 0 (by decide)
  have second : (AddressBytes.mk lo hi).secondByte = s.mem.read (s.regs.rsi + 1) :=
    read_byte s.mem s.regs.rsi 1 (by decide)
  have mappedFirst : (AddressBytes.mk lo hi).mappedFirst = s.mem.read (s.regs.rsi + 12) := by
    rw [show (AddressBytes.mk lo hi).mappedFirst = hi.extractLsb' (8*4) 8 from rfl,
      read_byte s.mem (s.regs.rsi + 8) 4 (by decide), BitVec.add_assoc]
    rfl
  have mappedSecond : (AddressBytes.mk lo hi).mappedSecond = s.mem.read (s.regs.rsi + 12 + 1) := by
    rw [show (AddressBytes.mk lo hi).mappedSecond = hi.extractLsb' (8*5) 8 from rfl,
      read_byte s.mem (s.regs.rsi + 8) 5 (by decide), BitVec.add_assoc, BitVec.add_assoc]
    rfl
  change tailAt base stop s (classifyBranches 6 ⟨lo, hi⟩) 29 (v6Plan ⟨lo, hi⟩).slots
    (v6Reads s.regs.rsi ⟨lo, hi⟩)
  have order : (([observe s (instructionAt 3)] ++ ([observe m (instructionAt 4)] ++
        [observe n (instructionAt 5)])) ++ [observe test (instructionAt 6)]).filterMap
      Observation.read = [(s.regs.rsi, 8), (s.regs.rsi + 8, 8)] := by
    change [(s.regs.rsi + (0 : Val) + (0 : Val), 8), (s.regs.rsi + (0 : Val) + 8, 8)] = _
    simp only [val_add_zero]
  have six : ¬((6 : Val) = 4#64) := by decide
  by_cases zero : lo = 0#64
  · have pick : Cc.eval .ne test.flags = false := by simp [Cc.eval, zf, zero]
    have branch := branchAt 6 16 7 tls tp .ne 33 rfl rfl rfl false pick
    have enter := before.trans branch
    have result := zeroFirstWord (live.keep enter.keep) rfl link
    simpa only [classifyBranches, if_neg six, if_neg (show ¬(lo ≠ 0#64) from fun different => different zero),
      v6Plan, v6Zero, v6Mapped, v6Reads, v6ZeroReads, v6MappedReads,
      Plan.prepend, truncate_extract, mappedFirst, mappedSecond, order,
      show hi.extractLsb' 32 8 = s.mem.read (s.regs.rsi + 12) from mappedFirst,
      show hi.extractLsb' 40 8 = s.mem.read (s.regs.rsi + 12 + 1) from mappedSecond] using result.prepend_exact enter rfl order
  · have pick : Cc.eval .ne test.flags = true := by simp [Cc.eval, zf, zero]
    have branch := branchAt 6 16 7 tls tp .ne 33 rfl rfl rfl true pick
    have enter := before.trans branch
    have result := v6_nonzero (live.keep enter.keep) rfl link
    simpa only [classifyBranches, if_neg six, if_pos zero, v6Plan, v6Reads, Plan.prepend, first, second, order]
      using (result.prepend enter rfl).weaken (by change 18 ≤ 29; decide)

theorem execute {base stop : Val} {s : Cpu}
    (live : Live base stop s) (pc : s.rip = pcAt base 0) (link : continuation s = stop)
    (family : inputFamily s = 4 ∨ inputFamily s = 6) :
    tailAt base stop s (classifyBranches (inputFamily s) (inputAddress s)) 32
      (plan (inputFamily s) (inputAddress s)).slots (publicReads s.regs.rdi (inputFamily s) (inputAddress s)) := by
  rcases family with family | family
  · obtain ⟨m, trace, head, count, readOrder, pos, addr, mem, remaining, stack⟩ :=
      familyHead live pc true (by change (inputFamily s == 4) = true; simp [family])
    have result := v4_body (live.keep head.keep) pos (remaining.trans link)
    rw [mem, addr] at result
    have complete := (result.prepend_exact head stack readOrder).weaken (show trace.length + 16 ≤ 32 by rw [count]; decide)
    rw [family]
    have first : (inputAddress s).firstByte = s.mem.read (s.regs.rdi + 16) := by
      simpa only [BitVec.add_zero] using read_byte s.mem (s.regs.rdi + 16) 0 (by decide)
    have second : (inputAddress s).secondByte = s.mem.read (s.regs.rdi + 16 + 1) :=
      read_byte s.mem (s.regs.rdi + 16) 1 (by decide)
    simpa only [classifyBranches, plan, Plan.prepend, publicReads, if_pos (rfl : (4 : Val) = 4#64),
      first, second, readOrder] using complete
  · obtain ⟨m, trace, head, count, readOrder, pos, addr, mem, remaining, stack⟩ :=
      familyHead live pc false (by change (inputFamily s == 4) = false; simp [family])
    have result := ipv6Tail (live.keep head.keep) pos (remaining.trans link)
    change tailAt base stop m (classifyBranches 6
      ⟨m.mem.readSize .q m.regs.rsi, m.mem.readSize .q (m.regs.rsi + 8)⟩) 29
      (v6Plan ⟨m.mem.readSize .q m.regs.rsi, m.mem.readSize .q (m.regs.rsi + 8)⟩).slots
      (v6Reads m.regs.rsi ⟨m.mem.readSize .q m.regs.rsi, m.mem.readSize .q (m.regs.rsi + 8)⟩) at result
    rw [mem, addr] at result
    rw [family]
    have six : ¬((6 : Val) = 4#64) := by decide
    have execution := (result.prepend_exact head stack readOrder).weaken (show trace.length + 29 ≤ 32 by rw [count]; decide)
    simpa only [plan, Plan.prepend, publicReads, if_neg six, readOrder, inputAddress] using execution

end Discv5.IPLAN.X86_64
