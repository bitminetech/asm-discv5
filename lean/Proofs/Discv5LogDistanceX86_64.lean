import Models.Discv5LogDistanceX86_64
import Proofs.Discv5LogDistanceEthLib

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace Discv5.LogDistance.X86_64

open X86 Discv5.Baseline

private structure Effect (before after : Cpu) (regs : Regs) (ip : Address) : Prop where
  regsEq : after.regs = regs
  ipEq : after.rip = ip
  preserved : protectedState before = protectedState after

private theorem Effect.memory {a b : Cpu} {regs : Regs} {ip : Address}
    (effect : Effect a b regs ip) : b.mem = a.mem :=
  (congrArg Cpu.mem effect.preserved).symm

private theorem Effect.running {a b : Cpu} {regs : Regs} {ip : Address}
    (effect : Effect a b regs ip) (running : a.ms = none) : b.ms = none :=
  (congrArg Cpu.ms effect.preserved).symm.trans running

private theorem and_full (v : Address) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "simp_machine" h:ident : tactic => `(tactic|
  simp [step, Cpu.stopped, $h:term, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView,
    Size.mask, Flags.logic, Flags.fromResult, Flags.addResult, Flags.subResult, and_full,
    protectedState, keptRegs])

private theorem initialize_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[0]! s) {s.regs with rax := 256} (s.rip + 5) := by
  change Effect s (step ⟨.mov .d (.reg .rax) (.imm 256), 5⟩ s) _ _
  constructor <;> simp_machine live

private theorem clear_index_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[1]! s) {s.regs with rcx := 0} (s.rip + 2) := by
  change Effect s (step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s) _ _
  constructor <;> simp_machine live

private theorem clear_result_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[11]! s) {s.regs with rax := 0} (s.rip + 2) := by
  change Effect s (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s) _ _
  constructor <;> simp_machine live

private theorem load_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[2]! s)
      {s.regs with rdx := s.mem.readSize .q (s.regs.rdi + s.regs.rcx)} (s.rip + 4) := by
  change Effect s (step ⟨.mov .q (.reg .rdx) (wordOperand .rdi), 4⟩ s) _ _
  constructor <;> simp_machine live <;> simp [wordOperand, Ea.addr, Ea.offset, Scale.toVal, Regs.get]

private theorem xor_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[3]! s)
      {s.regs with rdx := s.regs.rdx ^^^ s.mem.readSize .q (s.regs.rsi + s.regs.rcx)} (s.rip + 4) := by
  change Effect s (step ⟨.bin .xor .q (.reg .rdx) (wordOperand .rsi), 4⟩ s) _ _
  constructor <;> simp_machine live <;>
    simp [wordOperand, Ea.addr, Ea.offset, Scale.toVal, Regs.get, Cpu.readMem, Value.trunc, Size.mask,
      and_full]

private theorem swap_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[4]! s)
      {s.regs with rdx := Value.bswap .q s.regs.rdx} (s.rip + 3) := by
  change Effect s (step ⟨.bswap .q .rdx, 3⟩ s) _ _
  constructor <;> simp_machine live

private theorem test_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[5]! s) s.regs (s.rip + 3) ∧
    (step instructions[5]! s).flags.zf = (s.regs.rdx == 0#64) := by
  change Effect s (step ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ s) _ _ ∧
    (step ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ s).flags.zf = _
  exact ⟨by constructor <;> simp_machine live, by simp_machine live; simp [Value.isZero, Value.trunc, Size.mask, and_full]⟩

private theorem hit_branch_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 19#64) = true) :
    Effect s (step instructions[6]! s) s.regs (if s.flags.zf then s.rip + 2 else s.rip + 19) := by
  change Effect s (step ⟨.jcc .ne 17, 2⟩ s) _ _
  by_cases zf : s.flags.zf <;> constructor <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, Cpu.setRip, Cpu.setRipChecked,
      target, zf, BitVec.add_assoc, protectedState, keptRegs]

private theorem sub_effect (s : Cpu) (live : s.ms = none) (imm : Address) :
    Effect s (step ⟨.bin .sub .q (.reg .rax) (.imm imm), 4⟩ s)
      {s.regs with rax := s.regs.rax - imm} (s.rip + 4) := by
  constructor <;> simp_machine live <;> simp [Flags.sub, Flags.fromResult]

private theorem add_index_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[8]! s) {s.regs with rcx := s.regs.rcx + 8} (s.rip + 4) := by
  change Effect s (step ⟨.bin .add .q (.reg .rcx) (.imm 8), 4⟩ s) _ _
  constructor <;> simp_machine live <;> simp [Flags.add, Flags.fromResult]

private theorem compare_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[9]! s) s.regs (s.rip + 4) ∧
      (step instructions[9]! s).flags.cf = decide (s.regs.rcx.toNat < 32) := by
  change Effect s (step ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩ s) _ _ ∧
    (step ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩ s).flags.cf = _
  constructor
  · constructor <;> simp_machine live <;> simp [Flags.sub, Flags.fromResult]
  · simp_machine live
    simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Value.trunc, Size.mask, and_full]

private theorem back_branch_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 18446744073709551588#64) = true) :
    Effect s (step instructions[10]! s) s.regs
      (if s.flags.cf then s.rip + 18446744073709551588#64 else s.rip + 2) := by
  change Effect s (step ⟨.jcc .b (-30), 2⟩ s) _ _
  by_cases cf : s.flags.cf <;> constructor <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, Cpu.setRip, Cpu.setRipChecked,
      target, cf, BitVec.add_assoc, protectedState, keptRegs]

private theorem bitLength_bsr (value : BitVec 64) (nonzero : value ≠ 0#64) :
    Value.bitScanReverse .q value = bitLength value - 1 := by
  have leading (n : Nat) : Value.clzN value n = n - bitLengthUpTo value n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Value.clzN, bitLengthUpTo]
      split
      · omega
      · have := bitLength_bound value n
        omega
  have positive : bitLength value ≠ 0 := fun h => nonzero ((bitLength_zero_iff value).mp h)
  have bounded : bitLength value ≤ 64 := bitLength_bound value 64
  change 64 - 1 - Value.clzN (value &&& 18446744073709551615#64) 64 = _
  rw [and_full, leading]
  change 64 - 1 - (64 - bitLength value) = _
  omega

private theorem bit_scan_effect (s : Cpu) (live : s.ms = none) (hit : s.regs.rdx ≠ 0#64) :
    Effect s (step instructions[13]! s)
      {s.regs with rdx := BitVec.ofNat 64 (bitLength s.regs.rdx - 1)} (s.rip + 4) := by
  change Effect s (step ⟨.bitcnt .bsr .q .rdx (.reg .rdx), 4⟩ s) _ _
  constructor <;> simp_machine live <;>
    simp [bitScanStep, bitcntEncodable, show (Size.q != Size.b) = true from rfl, Cpu.undefBit, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Regs.set, Flags.bitScan, Value.isZero, Value.trunc, Size.mask, and_full, hit, bitLength_bsr,
      Value.writeView, protectedState, keptRegs, live]

private theorem add_result_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step instructions[15]! s) {s.regs with rax := s.regs.rax + s.regs.rdx} (s.rip + 3) := by
  change Effect s (step ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩ s) _ _
  constructor <;> simp_machine live <;> simp [Flags.add, Flags.fromResult]

private theorem return_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (continuation s) = true) :
    Effect s (step ⟨.ret, 1⟩ s) {s.regs with rsp := s.regs.rsp + 8} (continuation s) := by
  have canonicalTarget : canonical (s.mem.readSize .q s.regs.rsp) = true := target
  constructor <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem, Regs.get,
      Regs.set, canonicalTarget, Value.writeView, continuation, protectedState, keptRegs]

private theorem byteMask (i : Nat) : (255 : BitVec 64).getLsbD i = decide (i < 8) := by
  change ((BitVec.allOnes 8).setWidth 64).getLsbD i = _
  by_cases small : i < 8
  · have width : i < 64 := by omega
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, decide_eq_true width, decide_eq_true small, Bool.and_self]
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, decide_eq_false small, Bool.and_false]

set_option maxHeartbeats 2000000 in
private theorem swap_xor (a b : BitVec 64) :
    Value.bswap .q (a ^^^ b) = Value.bswap .q a ^^^ Value.bswap .q b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (Value.byteRev 8 ((a ^^^ b) &&& 18446744073709551615#64)).getLsbD i =
    (Value.byteRev 8 (a &&& 18446744073709551615#64) ^^^
      Value.byteRev 8 (b &&& 18446744073709551615#64)).getLsbD i
  simp only [and_full, Value.byteRev, show List.range 8 = [0,1,2,3,4,5,6,7] from by decide,
    List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, show ∀ j : Nat, (0 : BitVec 64).getLsbD j = false from fun _ => BitVec.getLsbD_zero, byteMask]
  have ranges : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases ranges with h | h | h | h | h | h | h | h <;>
    simp (discharger := omega) only [decide_eq_true, decide_eq_false, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_false]


private theorem fetch_at {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (i : Fin 17) (ip : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) :
    fetch base s = some instructions[i.val]! := by
  have within : offsets[i.val]! < 2 ^ 64 := by
    have small : ∀ j : Fin 17, offsets[j.val]! < 2 ^ 64 := by decide +kernel
    exact small i
  have diff : s.rip - base = BitVec.ofNat 64 offsets[i.val]! := by
    rw [ip, BitVec.add_comm, BitVec.add_sub_cancel]
  unfold fetch
  rw [loaded, diff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt within]
  have decoded := congrArg (fun xs : List (Option Instr) => xs[i.val]!) decoded_image
  simpa [getElem!_pos, show i.val < offsets.length from i.isLt,
    show i.val < instructions.length from i.isLt] using decoded

theorem Retires.trans {base : Address} {a b c : Cpu} {xs ys : List Access}
    (first : Retires base a xs b) (second : Retires base b ys c) : Retires base a (xs ++ ys) c := by
  induction first with
  | done => exact second
  | next i live fetched member step frame tail ih =>
    exact .next i live fetched member step frame (ih second)

theorem Retires.frame {base : Address} {a b : Cpu} {xs : List Access}
    (run : Retires base a xs b) : protectedState a = protectedState b := by
  induction run with
  | done => rfl
  | next _ _ _ _ _ frame _ ih => exact frame.trans ih

private theorem retire {base : Address} {s t : Cpu} {event : Access} {regs : Regs} {rip : Address}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (i : Fin 17)
    (ip : s.rip = base + BitVec.ofNat 64 offsets[i.val]!)
    (obs : observe instructions[i.val]! s = event)
    (effect : Effect s (step instructions[i.val]! s) regs rip)
    (eq : step instructions[i.val]! s = t) : Retires base s [event] t := by
  have member : instructions[i.val]! ∈ instructions := by
    rw [getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)]
    exact List.getElem_mem i.isLt
  rw [← obs]
  exact .next _ live (fetch_at loaded i ip) member eq (eq ▸ effect.preserved) (.done _)

private theorem add_offset (base : Address) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem scan {base a b : Address} {s : Cpu} {i : Nat}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 7)
    (left : s.regs.rdi = a) (right : s.regs.rsi = b)
    (idx : s.regs.rcx = BitVec.ofNat 64 (8 * i)) (jump : canonical (base + 40#64) = true) :
    ∃ t, Retires base s (scanTrace base a b i) t ∧
      t.regs = {s.regs with rdx := roundWord s.mem a b i} ∧
      t.rip = (if roundWord s.mem a b i = 0#64 then base + 23 else base + 40) := by
  let δ := BitVec.ofNat 64 (8 * i)
  let x := s.mem.readSize .q (a + δ)
  let y := s.mem.readSize .q (b + δ)
  let w := roundWord s.mem a b i
  let s1 := step instructions[2]! s
  have e1 := load_effect s live
  have p1 : s1.rip = base + 11 := by rw [show s1.rip = _ from e1.ipEq, pc]; exact add_offset base 7 4
  have g1 : s1.regs = {s.regs with rdx := x} := by simpa [left, idx, x, δ] using e1.regsEq
  have run1 : Retires base s [(base + 7, some (a + δ, 8))] s1 := by
    apply retire loaded live 2 pc _ e1 rfl
    change (s.rip, some ((Ea.addr { base := some .rdi, index := some .rcx } s (s.rip + 4)), 8)) = _
    simp [Ea.addr, Ea.offset, Scale.toVal, Regs.get, pc, left, idx, δ]
  let s2 := step instructions[3]! s1
  have e2 := xor_effect s1 (e1.running live)
  have p2 : s2.rip = base + 15 := by rw [show s2.rip = _ from e2.ipEq, p1]; exact add_offset base 11 4
  have mem1 : s1.mem = s.mem := e1.memory
  have g2 : s2.regs = {s.regs with rdx := x ^^^ y} := by
    simpa [g1, mem1, right, idx, y, δ] using e2.regsEq
  have run2 : Retires base s1 [(base + 11, some (b + δ, 8))] s2 := by
    apply retire (e1.memory ▸ loaded) (e1.running live) 3 p1 _ e2 rfl
    change (s1.rip, some ((Ea.addr { base := some .rsi, index := some .rcx } s1 (s1.rip + 4)), 8)) = _
    simp [Ea.addr, Ea.offset, Scale.toVal, Regs.get, p1, g1, right, idx, δ]
  let s3 := step instructions[4]! s2
  have e3 := swap_effect s2 (e2.running (e1.running live))
  have p3 : s3.rip = base + 18 := by rw [show s3.rip = _ from e3.ipEq, p2]; exact add_offset base 15 3
  have g3 : s3.regs = {s.regs with rdx := w} := by
    simpa [g2, swap_xor, w, roundWord, idWord, x, y, δ] using e3.regsEq
  have run3 : Retires base s2 [(base + 15, none)] s3 :=
    retire ((e2.memory.trans e1.memory) ▸ loaded) (e2.running (e1.running live)) 4 p2
      (by change (s2.rip, none) = _; rw [p2]) e3 rfl
  let s4 := step instructions[5]! s3
  obtain ⟨e4, zf⟩ := test_effect s3 (e3.running (e2.running (e1.running live)))
  have p4 : s4.rip = base + 21 := by rw [show s4.rip = _ from e4.ipEq, p3]; exact add_offset base 18 3
  have g4 : s4.regs = {s.regs with rdx := w} := e4.regsEq.trans g3
  have run4 : Retires base s3 [(base + 18, none)] s4 :=
    retire ((e3.memory.trans (e2.memory.trans e1.memory)) ▸ loaded)
      (e3.running (e2.running (e1.running live))) 5 p3 (by change (s3.rip, none) = _; rw [p3]) e4 rfl
  let t := step instructions[6]! s4
  have jp : canonical (s4.rip + 19#64) = true := by
    rw [p4, BitVec.add_assoc]
    exact jump
  have live4 := e4.running (e3.running (e2.running (e1.running live)))
  have e5 := hit_branch_effect s4 live4 jp
  have run5 : Retires base s4 [(base + 21, none)] t :=
    retire ((e4.memory.trans (e3.memory.trans (e2.memory.trans e1.memory))) ▸ loaded)
      live4 6 p4 (by change (s4.rip, none) = _; rw [p4]) e5 rfl
  refine ⟨t, run1.trans (run2.trans (run3.trans (run4.trans run5))), e5.regsEq.trans g4, ?_⟩
  change s4.flags.zf = _ at zf
  rw [e5.ipEq, zf, g3, p4]
  change (if w == 0#64 then base + 21 + 2 else base + 21 + 19) = _
  by_cases zero : w = 0#64 <;> simp [w] at zero <;> simp [w, zero, BitVec.add_assoc]


private theorem miss {base : Address} {s : Cpu} {i : Nat} (small : i < 4)
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 23)
    (idx : s.regs.rcx = BitVec.ofNat 64 (8 * i)) (jump : canonical (base + 7#64) = true) :
    ∃ t, Retires base s (missTrace base) t ∧
      t.regs = {s.regs with rax := s.regs.rax - 64, rcx := BitVec.ofNat 64 (8 * (i + 1))} ∧
      t.rip = (if i + 1 < 4 then base + 7 else base + 37) := by
  let δ := BitVec.ofNat 64 (8 * (i + 1))
  let s1 := step instructions[7]! s
  have e1 : Effect s s1 {s.regs with rax := s.regs.rax - 64} (s.rip + 4) := sub_effect s live 64
  have p1 : s1.rip = base + 27 := by rw [e1.ipEq, pc]; exact add_offset base 23 4
  have live1 := e1.running live
  have mem1 : s1.mem = s.mem := e1.memory
  have run1 : Retires base s [(base + 23, none)] s1 :=
    retire loaded live 7 pc (by change (s.rip, none) = _; rw [pc]) e1 rfl
  let s2 := step instructions[8]! s1
  have e2 := add_index_effect s1 live1
  have p2 : s2.rip = base + 31 := by rw [show s2.rip = _ from e2.ipEq, p1]; exact add_offset base 27 4
  have next : BitVec.ofNat 64 (8 * i) + 8#64 = δ := by
    rw [show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    simp [δ, Nat.mul_add]
  have g2 : s2.regs = {s.regs with rax := s.regs.rax - 64, rcx := δ} := by
    simpa [e1.regsEq, idx, next] using e2.regsEq
  have live2 := e2.running live1
  have mem2 : s2.mem = s.mem := e2.memory.trans mem1
  have run2 : Retires base s1 [(base + 27, none)] s2 :=
    retire (mem1 ▸ loaded) live1 8 p1 (by change (s1.rip, none) = _; rw [p1]) e2 rfl
  let s3 := step instructions[9]! s2
  obtain ⟨e3, cf⟩ := compare_effect s2 live2
  have p3 : s3.rip = base + 35 := by rw [show s3.rip = _ from e3.ipEq, p2]; exact add_offset base 31 4
  have live3 := e3.running live2
  have mem3 : s3.mem = s.mem := e3.memory.trans mem2
  have run3 : Retires base s2 [(base + 31, none)] s3 :=
    retire (mem2 ▸ loaded) live2 9 p2 (by change (s2.rip, none) = _; rw [p2]) e3 rfl
  let t := step instructions[10]! s3
  have jp : canonical (s3.rip + 18446744073709551588#64) = true := by
    rw [p3, BitVec.add_assoc]
    exact jump
  have e4 := back_branch_effect s3 live3 jp
  have run4 : Retires base s3 [(base + 35, none)] t :=
    retire (mem3 ▸ loaded) live3 10 p3 (by change (s3.rip, none) = _; rw [p3]) e4 rfl
  have c : s3.flags.cf = decide (i + 1 < 4) := by
    change s3.flags.cf = _ at cf
    rw [cf, g2]
    change decide (δ.toNat < 32) = _
    rw [show δ.toNat = 8 * (i + 1) from Nat.mod_eq_of_lt (by omega)]
    by_cases room : i + 1 < 4
    · simp [room, show 8 * (i + 1) < 32 by omega]
    · simp [room, show ¬ 8 * (i + 1) < 32 by omega]
  refine ⟨t, run1.trans (run2.trans (run3.trans run4)), e4.regsEq.trans (e3.regsEq.trans g2), ?_⟩
  rw [e4.ipEq, c, p3]
  by_cases room : i + 1 < 4 <;> simp [room, BitVec.add_assoc]

private theorem hit {base : Address} {s : Cpu} {n : Nat}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 40)
    (width : s.regs.rax = BitVec.ofNat 64 (64 * (n + 1))) (nz : s.regs.rdx ≠ 0#64)
    (ret : canonical (continuation s) = true) :
    ∃ t, Retires base s (hitTrace base s.regs.rsp) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.regs.rax = BitVec.ofNat 64 (64 * n + bitLength s.regs.rdx) := by
  let length := bitLength s.regs.rdx
  let index := BitVec.ofNat 64 (length - 1)
  let stepValue := BitVec.ofNat 64 (64 * n + 1)
  let s1 := step instructions[13]! s
  have e1 := bit_scan_effect s live nz
  have g1 : s1.regs = {s.regs with rdx := index} := e1.regsEq
  have p1 : s1.rip = base + 44 := by rw [show s1.rip = _ from e1.ipEq, pc]; exact add_offset base 40 4
  have live1 := e1.running live
  have mem1 : s1.mem = s.mem := e1.memory
  have run1 : Retires base s [(base + 40, none)] s1 :=
    retire loaded live 13 pc (by change (s.rip, none) = _; rw [pc]) e1 rfl
  let s2 := step instructions[14]! s1
  have e2 : Effect s1 s2 {s1.regs with rax := s1.regs.rax - 63} (s1.rip + 4) := sub_effect s1 live1 63
  have p2 : s2.rip = base + 48 := by rw [e2.ipEq, p1]; exact add_offset base 44 4
  have live2 := e2.running live1
  have mem2 : s2.mem = s.mem := e2.memory.trans mem1
  have sub : BitVec.ofNat 64 (64 * (n + 1)) - 63#64 = stepValue := by
    rw [show 63#64 = BitVec.ofNat 64 63 from rfl, BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by change 64 * (n + 1) - 63 = 64 * n + 1; omega)
  have g2 : s2.regs = {s.regs with rax := stepValue, rdx := index} := by
    simpa [g1, width, sub] using e2.regsEq
  have run2 : Retires base s1 [(base + 44, none)] s2 :=
    retire (mem1 ▸ loaded) live1 14 p1 (by change (s1.rip, none) = _; rw [p1]) e2 rfl
  let s3 := step instructions[15]! s2
  have e3 := add_result_effect s2 live2
  have p3 : s3.rip = base + 51 := by rw [show s3.rip = _ from e3.ipEq, p2]; exact add_offset base 48 3
  have live3 := e3.running live2
  have mem3 : s3.mem = s.mem := e3.memory.trans mem2
  have positive : length ≠ 0 := fun h => nz ((bitLength_zero_iff _).mp h)
  have sum : stepValue + index = BitVec.ofNat 64 (64 * n + length) := by
    dsimp [stepValue, index]
    rw [← BitVec.ofNat_add, show 64 * n + 1 + (length - 1) = 64 * n + length by omega]
  have g3 : s3.regs = {s.regs with rax := BitVec.ofNat 64 (64 * n + length), rdx := index} := by
    simpa [g2, sum] using e3.regsEq
  have run3 : Retires base s2 [(base + 48, none)] s3 :=
    retire (mem2 ▸ loaded) live2 15 p2 (by change (s2.rip, none) = _; rw [p2]) e3 rfl
  let t := step instructions[16]! s3
  have target : continuation s3 = continuation s := by simp [continuation, mem3, g3]
  have e4 : Effect s3 t {s3.regs with rsp := s3.regs.rsp + 8} (continuation s3) :=
    return_effect s3 live3 (by rw [target]; exact ret)
  have observation : observe instructions[16]! s3 = (base + 51, some (s.regs.rsp, 8)) := by
    change (s3.rip, some (s3.regs.rsp, 8)) = _
    rw [p3, g3]
  have loaded3 : ImageLoaded base s3.mem := by rw [mem3]; exact loaded
  have run4 : Retires base s3 [(base + 51, some (s.regs.rsp, 8))] t :=
    retire loaded3 live3 16 p3 observation e4 rfl
  have outStack : t.regs.rsp = s.regs.rsp + 8 := by
    have eff := congrArg Regs.rsp e4.regsEq
    change t.regs.rsp = s3.regs.rsp + 8 at eff
    have unchanged : s3.regs.rsp = s.regs.rsp := by rw [g3]
    exact eff.trans (congrArg (· + 8) unchanged)
  have outValue : t.regs.rax = BitVec.ofNat 64 (64 * n + length) :=
    (congrArg Regs.rax e4.regsEq).trans (congrArg Regs.rax g3)
  exact ⟨t, run1.trans (run2.trans (run3.trans run4)), e4.ipEq.trans target, outStack, outValue⟩

private theorem zero {base : Address} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + 37)
    (ret : canonical (continuation s) = true) :
    ∃ t, Retires base s (zeroTrace base s.regs.rsp) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0 := by
  let s1 := step instructions[11]! s
  have e1 := clear_result_effect s live
  have g1 : s1.regs = {s.regs with rax := 0} := e1.regsEq
  have p1 : s1.rip = base + 39 := by rw [show s1.rip = _ from e1.ipEq, pc]; exact add_offset base 37 2
  have live1 := e1.running live
  have mem1 : s1.mem = s.mem := e1.memory
  have run1 : Retires base s [(base + 37, none)] s1 :=
    retire loaded live 11 pc (by change (s.rip, none) = _; rw [pc]) e1 rfl
  let t := step instructions[12]! s1
  have target : continuation s1 = continuation s := by simp [continuation, mem1, g1]
  have e2 : Effect s1 t {s1.regs with rsp := s1.regs.rsp + 8} (continuation s1) :=
    return_effect s1 live1 (by rw [target]; exact ret)
  have run2 : Retires base s1 [(base + 39, some (s.regs.rsp, 8))] t :=
    retire (mem1 ▸ loaded) live1 12 p1 (by
      change (s1.rip, some (s1.regs.rsp, 8)) = _
      rw [p1, g1]) e2 rfl
  exact ⟨t, run1.trans run2, e2.ipEq.trans target, by rw [e2.regsEq, g1], by rw [e2.regsEq, g1]⟩


theorem Retires.memory {base : Address} {s t : Cpu} {trace : List Access} (run : Retires base s trace t) :
    t.mem = s.mem := (congrArg Cpu.mem run.frame).symm

theorem Retires.running {base : Address} {s t : Cpu} {trace : List Access} (run : Retires base s trace t)
    (live : s.ms = none) : t.ms = none := (congrArg Cpu.ms run.frame).symm.trans live

private theorem loop {base a b stack : Address} {s : Cpu} {i n : Nat} (rounds : i + n = 4)
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (pc : s.rip = (if n = 0 then base + 37 else base + 7))
    (left : s.regs.rdi = a) (right : s.regs.rsi = b) (stackReg : s.regs.rsp = stack)
    (index : s.regs.rcx = BitVec.ofNat 64 (8 * i))
    (width : s.regs.rax = BitVec.ofNat 64 (64 * n))
    (target7 : canonical (base + 7#64) = true) (target40 : canonical (base + 40#64) = true)
    (targetRet : canonical (continuation s) = true) :
    ∃ t, Retires base s (loopTrace base a b stack (roundWord s.mem a b) i n) t ∧
      t.rip = continuation s ∧ t.regs.rsp = stack + 8 ∧
      t.regs.rax = BitVec.ofNat 64 (wordDistance (roundWord s.mem a b) i n) := by
  induction n generalizing i s with
  | zero => simpa only [loopTrace, wordDistance, ← stackReg] using zero loaded live pc targetRet
  | succ n ih =>
    have start : s.rip = base + 7 := by simpa using pc
    obtain ⟨u, scanned, regs, rip⟩ := scan loaded live start left right index target40
    have ux : u.regs.rdx = roundWord s.mem a b i := congrArg Regs.rdx regs
    have us : u.regs.rsp = stack := (congrArg Regs.rsp regs).trans stackReg
    have ud : continuation u = continuation s := by
      simp [continuation, scanned.memory, us, stackReg]
    by_cases zeroWord : roundWord s.mem a b i = 0#64
    · have missPC : u.rip = base + 23 := by simpa [zeroWord] using rip
      obtain ⟨v, missed, vr, vp⟩ := miss (by omega : i < 4) (scanned.memory ▸ loaded)
        (scanned.running live) missPC ((congrArg Regs.rcx regs).trans index) target7
      have vm : v.mem = s.mem := missed.memory.trans scanned.memory
      have vpc : v.rip = (if n = 0 then base + 37 else base + 7) := by
        rw [vp]
        by_cases hn : n = 0
        · rw [if_pos hn, if_neg (by omega : ¬ i + 1 < 4)]
        · rw [if_neg hn, if_pos (by omega : i + 1 < 4)]
      have vwidth : v.regs.rax = BitVec.ofNat 64 (64 * n) := by
        rw [vr, regs]
        change s.regs.rax - BitVec.ofNat 64 64 = _
        rw [width, BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have vl : v.regs.rdi = a := (congrArg Regs.rdi vr).trans ((congrArg Regs.rdi regs).trans left)
      have vright : v.regs.rsi = b := (congrArg Regs.rsi vr).trans ((congrArg Regs.rsi regs).trans right)
      have vs : v.regs.rsp = stack := (congrArg Regs.rsp vr).trans us
      have vd : continuation v = continuation s := by simp [continuation, vm, vs, stackReg]
      obtain ⟨t, tail, ret, rsp, value⟩ := ih (i := i + 1) (s := v) (by omega) (vm ▸ loaded)
        (missed.running (scanned.running live)) vpc vl vright vs (congrArg Regs.rcx vr) vwidth
        (by rw [vd]; exact targetRet)
      refine ⟨t, ?_, ret.trans vd, rsp, ?_⟩
      · rw [vm] at tail
        simpa only [loopTrace, zeroWord, if_true] using scanned.trans (missed.trans tail)
      · simpa only [wordDistance, zeroWord, if_true, vm] using value
    · have hitPC : u.rip = base + 40 := by simpa [zeroWord] using rip
      have uwidth : u.regs.rax = BitVec.ofNat 64 (64 * (n + 1)) :=
        (congrArg Regs.rax regs).trans width
      obtain ⟨t, tail, ret, rsp, value⟩ := hit (scanned.memory ▸ loaded)
        (scanned.running live) hitPC uwidth (fun h => zeroWord (ux ▸ h)) (by rw [ud]; exact targetRet)
      rw [us] at tail rsp
      refine ⟨t, ?_, ret.trans ud, rsp, ?_⟩
      · simpa only [loopTrace, zeroWord, if_false] using scanned.trans tail
      · simpa only [wordDistance, zeroWord, if_false, ux] using value

theorem wordDistance_reference (m : Mem) (a b : Address) :
    wordDistance (roundWord m a b) 0 4 = reference (readNodeId m a) (readNodeId m b) := by
  rw [reference_as_bits]
  unfold readNodeId
  rw [BitVec.xor_append, BitVec.xor_append, BitVec.xor_append]
  simp only [bitLength_append]
  by_cases h0 : idWord m a 0 ^^^ idWord m b 0 = 0#64
  · by_cases h1 : idWord m a 1 ^^^ idWord m b 1 = 0#64
    · by_cases h2 : idWord m a 2 ^^^ idWord m b 2 = 0#64
      · by_cases h3 : idWord m a 3 ^^^ idWord m b 3 = 0#64
        · simp [wordDistance, roundWord, h0, h1, h2, h3, (bitLength_zero_iff (0#64)).2 rfl]
        · simp [wordDistance, roundWord, h0, h1, h2, h3]
      · simp [wordDistance, roundWord, h0, h1, h2]
    · simp [wordDistance, roundWord, h0, h1]
  · simp [wordDistance, roundWord, h0]

theorem replay {s : Cpu} (loaded : ImageLoaded s.rip s.mem) (live : s.ms = none)
    (loopTarget : canonical (s.rip + 7#64) = true) (hitTarget : canonical (s.rip + 40#64) = true)
    (returnTarget : canonical (continuation s) = true) :
    ∃ t, Retires s.rip s (callTrace s) t ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.regs.rax = BitVec.ofNat 64 (reference (readNodeId s.mem s.regs.rdi) (readNodeId s.mem s.regs.rsi)) := by
  let s1 := step instructions[0]! s
  have e1 := initialize_effect s live
  have live1 := e1.running live
  have mem1 : s1.mem = s.mem := e1.memory
  have ip1 : s1.rip = s.rip + 5 := e1.ipEq
  have g1 : s1.regs = {s.regs with rax := 256} := e1.regsEq
  have run1 : Retires s.rip s [(s.rip, none)] s1 :=
    retire loaded live 0 (BitVec.add_zero _).symm rfl e1 rfl
  let s2 := step instructions[1]! s1
  have e2 := clear_index_effect s1 live1
  have mem2 : s2.mem = s.mem := e2.memory.trans mem1
  have g2 : s2.regs = {s.regs with rax := 256, rcx := 0} := by simpa [g1] using e2.regsEq
  have ip2 : s2.rip = s.rip + 7 := by rw [show s2.rip = _ from e2.ipEq, ip1]; exact add_offset s.rip 5 2
  have run2 : Retires s.rip s1 [(s.rip + 5, none)] s2 :=
    retire (mem1 ▸ loaded) live1 1 ip1 (by change (s1.rip, none) = _; rw [ip1]) e2 rfl
  have rt : continuation s2 = continuation s := by simp [continuation, mem2, g2]
  obtain ⟨t, tail, rip, stack, value⟩ := loop (base := s.rip) (s := s2) (n := 4) (i := 0)
    (a := s.regs.rdi) (b := s.regs.rsi) (stack := s.regs.rsp) rfl (mem2 ▸ loaded)
    (e2.running live1) (by simpa using ip2) (by rw [g2]) (by rw [g2])
    (by rw [g2]) (congrArg Regs.rcx g2) (congrArg Regs.rax g2) loopTarget hitTarget
    (by rw [rt]; exact returnTarget)
  rw [mem2] at tail value
  exact ⟨t, run1.trans (run2.trans tail), rip.trans rt, stack,
    (wordDistance_reference _ _ _) ▸ value⟩

end Discv5.LogDistance.X86_64
