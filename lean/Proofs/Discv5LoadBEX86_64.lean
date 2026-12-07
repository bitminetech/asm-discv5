import Models.Discv5LoadBEX86_64
import Proofs.Discv5LoadBE

namespace Discv5.LoadBE.X86_64

open X86

private structure Effect (before after : Cpu) (regs : Regs) (ip : Val) : Prop where
  regsEq : after.regs = regs
  ipEq : after.rip = ip
  preserved : protectedState after = protectedState before

private theorem Effect.memory {a b : Cpu} {regs : Regs} {ip : Val}
    (effect : Effect a b regs ip) : b.mem = a.mem := by
  have h := congrArg Cpu.mem effect.preserved
  exact h

private theorem Effect.running {a b : Cpu} {regs : Regs} {ip : Val}
    (effect : Effect a b regs ip) (running : a.ms = none) : b.ms = none := by
  have h := congrArg Cpu.ms effect.preserved
  exact h.trans running

private theorem Effect.direction {a b : Cpu} {regs : Regs} {ip : Val}
    (effect : Effect a b regs ip) : b.flags.df = a.flags.df := by
  have h := congrArg (fun s : Cpu => s.flags.df) effect.preserved
  exact h

private theorem and_full (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

private theorem clear_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step clear s) {s.regs with rax := 0} (s.rip + 2#64) := by
  constructor <;>
    simp [clear, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Flags.logic, Flags.fromResult, protectedState]

private theorem test_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step test s) s.regs (s.rip + 3#64) ∧
      (step test s).flags.zf = (s.regs.rsi == 0#64) := by
  constructor
  · constructor <;>
      simp [test, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get,
        Flags.logic, Flags.fromResult, protectedState]
  · simp [test, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get,
      Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, and_full]

private theorem branch_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 20#64) = true) :
    Effect s (step branch s) s.regs (if s.flags.zf then s.rip + 20#64 else s.rip + 2#64) := by
  by_cases take : s.flags.zf <;> constructor <;>
    simp [branch, step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, Cpu.setRip,
      Cpu.setRipChecked, target, take, BitVec.add_assoc, protectedState]

private theorem shift_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step shiftByte s) {s.regs with rax := s.regs.rax <<< 8} (s.rip + 4#64) := by
  have shiftCount : Flags.shiftCount .q 8#8 = 8 := rfl
  have df (s : Cpu) (a b : Val) (cf ofl af : Bool) :
      (Flags.shiftFlags .shl .q a b 8 cf ofl af s.flags).df = s.flags.df := rfl
  constructor <;>
    simp [shiftByte, step, Cpu.stopped, live, Op.lockIllegal, shiftCount, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.get, Regs.set, Value.trunc, Size.mask, and_full, df, protectedState]

private theorem byte_mask (byte : BitVec 8) :
    byte.zeroExtend 64 &&& 255#64 = byte.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have bound := byte.isLt
  simp only [BitVec.toNat_and, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change byte.toNat &&& (2 ^ 8 - 1) = byte.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bound]

private theorem load_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step loadByte s) {s.regs with rcx := (s.mem.read s.regs.rdi).zeroExtend 64} (s.rip + 3#64) := by
  constructor <;>
    simp [loadByte, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
      Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Regs.set,
      Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, byte_mask, protectedState]
  have bound := (s.mem.read s.regs.rdi).isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change (s.mem.read s.regs.rdi).toNat &&& (2 ^ 32 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

private theorem combine_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step combine s) {s.regs with rax := s.regs.rax ||| s.regs.rcx} (s.rip + 3#64) := by
  constructor <;>
    simp [combine, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, and_full,
      Flags.logic, Flags.fromResult, protectedState]

private theorem advance_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step advancePointer s) {s.regs with rdi := s.regs.rdi + 1} (s.rip + 3#64) := by
  have df (a : Val) (flags : Flags) : (Flags.inc .q a flags).df = flags.df := rfl
  constructor <;>
    simp [advancePointer, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, and_full, Flags.addResult, df, protectedState]

private theorem decrease_effect (s : Cpu) (live : s.ms = none) :
    Effect s (step decreaseCount s) {s.regs with rsi := s.regs.rsi - 1} (s.rip + 3#64) := by
  have df (a : Val) (flags : Flags) : (Flags.dec .q a flags).df = flags.df := rfl
  constructor <;>
    simp [decreaseCount, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, and_full, Flags.subResult, df, protectedState]

private theorem back_distance (ip : Val) : ip + 2#64 + 18446744073709551593#64 = ip - 21#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem back_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip - 21#64) = true) :
    Effect s (step again s) s.regs (s.rip - 21#64) := by
  constructor <;>
    simp [again, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked,
      back_distance, target, protectedState]

private theorem return_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Effect s (step ret s) {s.regs with rsp := s.regs.rsp + 8} (s.mem.readSize .q s.regs.rsp) := by
  constructor <;>
    simp [ret, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem, Regs.get,
      Regs.set, target, Value.writeView, protectedState]

theorem Retires.trans {base : Val} {a b c : Cpu} {first second : List Access}
    (left : Retires base a first b) (right : Retires base b second c) :
    Retires base a (first ++ second) c := by
  induction left with
  | done => exact right
  | next i live fetched member memory rest ih => exact .next i live fetched member memory (ih right)

theorem replay_deterministic {base : Val} {s l r : Cpu} {left right : List Access}
    (runLeft : Retires base s left l) (runRight : Retires base s right r)
    (sameLength : left.length = right.length) : l = r ∧ left = right := by
  induction runLeft generalizing right r with
  | done =>
    cases runRight with
    | done => exact ⟨rfl, rfl⟩
    | next => simp at sameLength
  | next i live fetched _ _ rest ih =>
    cases runRight with
    | done => simp at sameLength
    | next j liveOther fetchedOther _ _ restOther =>
      cases Option.some.inj (fetched.symm.trans fetchedOther)
      obtain ⟨rfl, rfl⟩ := ih restOther (by simpa using sameLength)
      exact ⟨rfl, rfl⟩

private theorem fetched_at {s : Cpu} {base : Val} {i : Instr} {offset : Nat}
    (image : ImageLoaded base s.mem) (inImage : offset < 2 ^ 64)
    (pc : s.rip = base + BitVec.ofNat 64 offset)
    (decoded : decode (byteImage.drop offset) = some i) :
    fetch base s = some i := by
  unfold fetch
  rw [show memoryImage base s.mem = byteImage from image, pc, BitVec.add_comm base,
    BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt inImage]
  exact decoded

private theorem retire_at {s : Cpu} {base : Val} {i : Instr} {offset : Nat}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (inImage : offset < 2 ^ 64)
    (pc : s.rip = base + BitVec.ofNat 64 offset)
    (decoded : decode (byteImage.drop offset) = some i) (member : i ∈ instructions)
    (memory : (step i s).mem = s.mem) : Retires base s [observe i s] (step i s) :=
  .next i live (fetched_at image inImage pc decoded) member memory (.done _)

private theorem loopTrace_length (base pointer stack : Val) (n : Nat) :
    (loopTrace base pointer stack n).length = 8 * n + 3 := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih =>
    simp [loopTrace, roundTrace, ih]
    omega

theorem callTrace_length (base pointer stack : Val) (n : Nat) :
    (callTrace base pointer stack n).length = 8 * n + 4 := by
  simp [callTrace, loopTrace_length]

private theorem at_entry {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base) :
    Retires base s [(base, none)] (step clear s) := by
  have run := retire_at (i := clear) (offset := 0) image live (by decide) (by simpa using pc)
    (by decide +kernel) (by simp [instructions]) (clear_effect s live).memory
  have eq : observe clear s = (base, none) := by simp [observe, clear, pc]
  rwa [eq] at run

private theorem at_test {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 2#64) (target : canonical (base + 25#64) = true) :
    let checked := step test s
    let branched := step branch checked
    Retires base s [(base + 2, none), (base + 5, none)] branched ∧
    Effect s branched s.regs (if s.regs.rsi = 0#64 then base + 25#64 else base + 7#64) := by
  let checked := step test s
  obtain ⟨first, zf⟩ := test_effect s live
  have checkedPc : checked.rip = base + 5#64 := by
    rw [first.ipEq, pc, BitVec.add_assoc]
    rfl
  have checkedImage : ImageLoaded base checked.mem := first.memory.symm ▸ image
  have htarget : canonical (checked.rip + 20#64) = true := by
    rw [checkedPc, BitVec.add_assoc]
    exact target
  have second := branch_effect checked (first.running live) htarget
  have firstRun := retire_at (i := test) (offset := 2) image live (by decide) pc (by decide +kernel) (by simp [instructions]) first.memory
  have secondRun := retire_at (i := branch) (offset := 5) checkedImage (first.running live)
    (by decide) checkedPc (by decide +kernel) (by simp [instructions]) second.memory
  have firstObs : observe test s = (base + 2#64, none) := by simp [observe, test, pc]
  have secondObs : observe branch checked = (base + 5#64, none) := by
    simp [observe, branch, checkedPc]
  rw [firstObs] at firstRun
  rw [secondObs] at secondRun
  refine ⟨firstRun.trans secondRun, ⟨second.regsEq.trans first.regsEq, ?_,
    second.preserved.trans first.preserved⟩⟩
  rw [second.ipEq, checkedPc, zf]
  by_cases empty : s.regs.rsi = 0#64 <;> simp [empty, BitVec.add_assoc]

private theorem Effect.image {a b : Cpu} {regs : Regs} {ip base : Val}
    (effect : Effect a b regs ip) (image : ImageLoaded base a.mem) : ImageLoaded base b.mem :=
  effect.memory.symm ▸ image

private theorem at_round {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 2#64) (nonempty : s.regs.rsi ≠ 0#64)
    (exitTarget : canonical (base + 25#64) = true) (loopTarget : canonical (base + 2#64) = true) :
    ∃ after, Retires base s (roundTrace base s.regs.rdi) after ∧
      Effect s after
        { s.regs with
          rax := appendByte s.regs.rax (UInt8.ofBitVec (s.mem.read s.regs.rdi))
          rcx := (s.mem.read s.regs.rdi).zeroExtend 64
          rdi := s.regs.rdi + 1
          rsi := s.regs.rsi - 1 } (base + 2#64) := by
  let guard := step branch (step test s)
  let shifted := step shiftByte guard
  let loaded := step loadByte shifted
  let combined := step combine loaded
  let advanced := step advancePointer combined
  let decremented := step decreaseCount advanced
  let after := step again decremented
  obtain ⟨guardRun, guardEffect⟩ := at_test image live pc exitTarget
  have guardPc : guard.rip = base + 7#64 := by simpa [nonempty] using guardEffect.ipEq
  have guardLive := guardEffect.running live
  have guardImage := guardEffect.image image
  have shiftEffect := shift_effect guard guardLive
  have shiftPc : shifted.rip = base + 11#64 := by
    rw [shiftEffect.ipEq, guardPc, BitVec.add_assoc]
    rfl
  have shiftLive := shiftEffect.running guardLive
  have shiftImage := shiftEffect.image guardImage
  have loadEffect := load_effect shifted shiftLive
  have loadPc : loaded.rip = base + 14#64 := by
    rw [loadEffect.ipEq, shiftPc, BitVec.add_assoc]
    rfl
  have loadLive := loadEffect.running shiftLive
  have loadImage := loadEffect.image shiftImage
  have combineEffect := combine_effect loaded loadLive
  have combinePc : combined.rip = base + 17#64 := by
    rw [combineEffect.ipEq, loadPc, BitVec.add_assoc]
    rfl
  have combineLive := combineEffect.running loadLive
  have combineImage := combineEffect.image loadImage
  have advanceEffect := advance_effect combined combineLive
  have advancePc : advanced.rip = base + 20#64 := by
    rw [advanceEffect.ipEq, combinePc, BitVec.add_assoc]
    rfl
  have advanceLive := advanceEffect.running combineLive
  have advanceImage := advanceEffect.image combineImage
  have decreaseEffect := decrease_effect advanced advanceLive
  have decreasePc : decremented.rip = base + 23#64 := by
    rw [decreaseEffect.ipEq, advancePc, BitVec.add_assoc]
    rfl
  have decreaseLive := decreaseEffect.running advanceLive
  have decreaseImage := decreaseEffect.image advanceImage
  have backPc : decremented.rip - 21#64 = base + 2#64 := by
    rw [decreasePc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have backEffect := back_effect decremented decreaseLive (backPc.symm ▸ loopTarget)
  have shiftRun := retire_at (i := shiftByte) (offset := 7) guardImage guardLive
    (by decide) guardPc (by decide +kernel) (by simp [instructions]) shiftEffect.memory
  have loadRun := retire_at (i := loadByte) (offset := 11) shiftImage shiftLive
    (by decide) shiftPc (by decide +kernel) (by simp [instructions]) loadEffect.memory
  have combineRun := retire_at (i := combine) (offset := 14) loadImage loadLive
    (by decide) loadPc (by decide +kernel) (by simp [instructions]) combineEffect.memory
  have advanceRun := retire_at (i := advancePointer) (offset := 17) combineImage combineLive
    (by decide) combinePc (by decide +kernel) (by simp [instructions]) advanceEffect.memory
  have decreaseRun := retire_at (i := decreaseCount) (offset := 20) advanceImage advanceLive
    (by decide) advancePc (by decide +kernel) (by simp [instructions]) decreaseEffect.memory
  have backRun := retire_at (i := again) (offset := 23) decreaseImage decreaseLive
    (by decide) decreasePc (by decide +kernel) (by simp [instructions]) backEffect.memory
  have shiftObs : observe shiftByte guard = (base + 7#64, none) := by
    simp [observe, shiftByte, guardPc]
  have loadObs : observe loadByte shifted = (base + 11#64, some (s.regs.rdi, 1)) := by
    simp [observe, loadByte, shiftPc, Ea.addr, Ea.offset, Regs.get, Size.bytes]
    rw [shiftEffect.regsEq, guardEffect.regsEq]
  have combineObs : observe combine loaded = (base + 14#64, none) := by
    simp [observe, combine, loadPc]
  have advanceObs : observe advancePointer combined = (base + 17#64, none) := by
    simp [observe, advancePointer, combinePc]
  have decreaseObs : observe decreaseCount advanced = (base + 20#64, none) := by
    simp [observe, decreaseCount, advancePc]
  have backObs : observe again decremented = (base + 23#64, none) := by
    simp [observe, again, decreasePc]
  rw [shiftObs] at shiftRun
  rw [loadObs] at loadRun
  rw [combineObs] at combineRun
  rw [advanceObs] at advanceRun
  rw [decreaseObs] at decreaseRun
  rw [backObs] at backRun
  have run := (((((guardRun.trans shiftRun).trans loadRun).trans combineRun).trans
    advanceRun).trans decreaseRun).trans backRun
  have preserves := backEffect.preserved.trans (decreaseEffect.preserved.trans
    (advanceEffect.preserved.trans (combineEffect.preserved.trans
      (loadEffect.preserved.trans (shiftEffect.preserved.trans guardEffect.preserved)))))
  refine ⟨after, run, ⟨?_, backEffect.ipEq.trans backPc, preserves⟩⟩
  rw [backEffect.regsEq, decreaseEffect.regsEq, advanceEffect.regsEq, combineEffect.regsEq,
    loadEffect.regsEq, shiftEffect.regsEq, guardEffect.regsEq, shiftEffect.memory, guardEffect.memory]
  rfl

private theorem at_return {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 2#64) (empty : s.regs.rsi = 0#64)
    (exitTarget : canonical (base + 25#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ final, Retires base s (returnTrace base s.regs.rsp) final ∧
      Effect s final {s.regs with rsp := s.regs.rsp + 8} (s.mem.readSize .q s.regs.rsp) ∧
      { final.flags with af := false } = { pf := true, zf := true, df := s.flags.df } := by
  let guard := step branch (step test s)
  obtain ⟨guardRun, guardEffect⟩ := at_test image live pc exitTarget
  have guardPc : guard.rip = base + 25#64 := by simpa [empty] using guardEffect.ipEq
  have guardLive := guardEffect.running live
  have guardImage := guardEffect.image image
  have retTarget : canonical (guard.mem.readSize .q guard.regs.rsp) = true := by
    rwa [guardEffect.memory, guardEffect.regsEq]
  have retEffect := return_effect guard guardLive retTarget
  have retRun := retire_at (i := ret) (offset := 25) guardImage guardLive
    (by decide) guardPc (by decide +kernel) (by simp [instructions]) retEffect.memory
  have retObs : observe ret guard = (base + 25#64, some (s.regs.rsp, 8)) := by
    simp [observe, ret, guardPc]
    rw [guardEffect.regsEq]
  rw [retObs] at retRun
  refine ⟨step ret guard, guardRun.trans retRun,
    ⟨?_, ?_, retEffect.preserved.trans guardEffect.preserved⟩, ?_⟩
  · rw [retEffect.regsEq, guardEffect.regsEq]
  · rw [retEffect.ipEq, guardEffect.memory, guardEffect.regsEq]
  · have firstLive := (test_effect s live).1.running live
    have testFlags : { (step test s).flags with af := false } =
        { pf := true, zf := true, df := s.flags.df } := by
      simp [test, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
        Cpu.getReg, Regs.get, empty, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Value.trunc,
        Flags.logic, Flags.fromResult]
      decide +kernel
    have branchFlags : guard.flags = (step test s).flags := by
      change (step branch (step test s)).flags = _
      have target : canonical ((step test s).rip + 20#64) = true := by
        rw [(test_effect s live).1.ipEq, pc, BitVec.add_assoc, BitVec.add_assoc]
        exact exitTarget
      generalize step test s = checked at firstLive target ⊢
      by_cases take : checked.flags.zf <;>
        simp [branch, step, Cpu.stopped, firstLive, Op.lockIllegal, Cc.eval, take,
          Cpu.setRipChecked, Cpu.setRip, BitVec.add_assoc, target]
    have retFlags : (step ret guard).flags = guard.flags := by
      have liveGuard : guard.ms = none := guardLive
      simp [ret, step, Cpu.stopped, liveGuard, Op.lockIllegal, Cpu.readMem, Regs.get,
        retTarget, Cpu.setReg]
    rwa [retFlags, branchFlags]

private theorem inputBytes_length (memory : Mem) (pointer : Val) (n : Nat) :
    (inputBytes memory pointer n).length = n := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih => simp [inputBytes, ih]

private theorem count_positive (n : Nat) (small : n + 1 ≤ 8) :
    BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
  intro h
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n + 1 < 2 ^ 64 by omega)] at hn
  change n + 1 = 0 at hn
  omega

private theorem count_previous (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_sub_ofNat_of_le (w := 64) (n + 1) 1 (by decide) (by omega)]
  exact congrArg _ (by omega)

private theorem runLoop (base : Val) (n : Nat) (s : Cpu)
    (small : n ≤ 8) (image : ImageLoaded base s.mem) (live : s.ms = none)
    (pc : s.rip = base + 2#64) (count : s.regs.rsi = BitVec.ofNat 64 n)
    (exitTarget : canonical (base + 25#64) = true) (loopTarget : canonical (base + 2#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ final, Retires base s (loopTrace base s.regs.rdi s.regs.rsp n) final ∧
      final.regs.rax = accumulate s.regs.rax (inputBytes s.mem s.regs.rdi n) ∧ Returns s final ∧
      ScratchResult s final n (inputBytes s.mem s.regs.rdi n) := by
  induction n generalizing s with
  | zero =>
    obtain ⟨final, run, effect, flags⟩ := at_return image live pc count exitTarget returnTarget
    refine ⟨final, run, ?_, ⟨effect.ipEq, ?_, ?_, effect.preserved, flags⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [effect.regsEq]
      rfl
    · rw [effect.regsEq]
    · rw [effect.regsEq]
      rfl
    · rwa [effect.regsEq]
    · rw [effect.regsEq]
      simp
    · rw [effect.regsEq]
      rfl
  | succ n ih =>
    have nonempty : s.regs.rsi ≠ 0#64 := count ▸ count_positive n small
    obtain ⟨after, headRun, headEffect⟩ := at_round image live pc nonempty exitTarget loopTarget
    have nextCount : after.regs.rsi = BitVec.ofNat 64 n := by
      rw [headEffect.regsEq]
      change s.regs.rsi - 1#64 = _
      rw [count, count_previous]
    have nextPointer : after.regs.rdi = s.regs.rdi + 1 := by rw [headEffect.regsEq]
    have sameStack : after.regs.rsp = s.regs.rsp := by rw [headEffect.regsEq]
    have nextReturn : canonical (after.mem.readSize .q after.regs.rsp) = true := by
      rwa [headEffect.memory, sameStack]
    obtain ⟨final, tailRun, result, returned, scratch⟩ := ih after (by omega) (headEffect.image image)
      (headEffect.running live) headEffect.ipEq nextCount nextReturn
    refine ⟨final, ?_, ?_, ⟨?_, returned.stack.trans (congrArg (· + 8) sameStack), ?_,
      returned.ambient.trans headEffect.preserved, ?_⟩, ⟨scratch.count, ?_, ?_⟩⟩
    · have joined := headRun.trans tailRun
      rw [nextPointer, sameStack] at joined
      exact joined
    · rw [result, headEffect.memory, nextPointer, headEffect.regsEq]
      rfl
    · rw [returned.address, sameStack, headEffect.memory]
    · rw [returned.registers, headEffect.regsEq]
      rfl
    · rw [returned.definedFlags, headEffect.direction]
    · rw [scratch.pointer, nextPointer]
      simp [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]
    · rw [scratch.octet, headEffect.memory, nextPointer, headEffect.regsEq]
      rfl

/-- Replay of the linked symbol under x86lean step semantics, using bytes from the initial memory
image. The return consumes one caller return word. The byte input and memory are unchanged. -/
theorem replay_with_scratch (s : Cpu) (n : Nat) (small : n ≤ 8)
    (image : ImageLoaded s.rip s.mem) (live : s.ms = none) (count : s.regs.rsi = BitVec.ofNat 64 n)
    (exitTarget : canonical (s.rip + 25#64) = true) (loopTarget : canonical (s.rip + 2#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ final, Retires s.rip s (callTrace s.rip s.regs.rdi s.regs.rsp n) final ∧
      final.regs.rax.toNat = reference (inputBytes s.mem s.regs.rdi n) ∧ Returns s final ∧
      ScratchResult s final n (inputBytes s.mem s.regs.rdi n) := by
  let start := step clear s
  have firstRun := at_entry image live rfl
  have firstEffect := clear_effect s live
  have startReturn : canonical (start.mem.readSize .q start.regs.rsp) = true := by
    rwa [firstEffect.memory, firstEffect.regsEq]
  obtain ⟨final, loopRun, result, returned, scratch⟩ := runLoop s.rip n start small (firstEffect.image image)
    (firstEffect.running live) firstEffect.ipEq (by rwa [firstEffect.regsEq]) exitTarget loopTarget startReturn
  have startPointer : start.regs.rdi = s.regs.rdi := by rw [firstEffect.regsEq]
  have startStack : start.regs.rsp = s.regs.rsp := by rw [firstEffect.regsEq]
  refine ⟨final, ?_, ?_, ⟨?_, returned.stack.trans (congrArg (· + 8) startStack), ?_,
    returned.ambient.trans firstEffect.preserved, ?_⟩, ⟨scratch.count, ?_, ?_⟩⟩
  · have joined := firstRun.trans loopRun
    rw [startPointer, startStack] at joined
    exact joined
  · rw [result, firstEffect.memory, startPointer, firstEffect.regsEq]
    apply accumulate_matches_reference
    rwa [inputBytes_length]
  · rw [returned.address, startStack, firstEffect.memory]
  · rw [returned.registers, firstEffect.regsEq]
    rfl

  · rw [returned.definedFlags, firstEffect.direction]
  · rw [scratch.pointer, startPointer]
  · rw [scratch.octet, firstEffect.memory, startPointer, firstEffect.regsEq]

theorem replay (s : Cpu) (n : Nat) (small : n ≤ 8)
    (image : ImageLoaded s.rip s.mem) (live : s.ms = none) (count : s.regs.rsi = BitVec.ofNat 64 n)
    (exitTarget : canonical (s.rip + 25#64) = true) (loopTarget : canonical (s.rip + 2#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ final, Retires s.rip s (callTrace s.rip s.regs.rdi s.regs.rsp n) final ∧
      final.regs.rax.toNat = reference (inputBytes s.mem s.regs.rdi n) ∧ Returns s final := by
  obtain ⟨final, run, value, preserved, _⟩ :=
    replay_with_scratch s n small image live count exitTarget loopTarget returnTarget
  exact ⟨final, run, value, preserved⟩

end Discv5.LoadBE.X86_64
