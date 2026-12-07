import Models.Discv5LogDistanceARM64
import Proofs.Discv5LogDistanceEthLib

set_option linter.unusedSimpArgs false

namespace Discv5.LogDistance.ARM64

open Arm64 Discv5.Baseline

theorem decoded_image : words.map decode = instructions.map some := by
  decide +kernel

private theorem fetch_at {base : Address} {memory : Memory}
    (loaded : ImageLoaded base memory) (i : Fin 16) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some instructions[i.val]! := by
  obtain ⟨alignment, executable, word⟩ := loaded i
  have unhooked (address : Address) : (program base).externAt? address = none := rfl
  simp only [Program.fetchMem, unhooked, Option.isSome_none, Bool.false_eq_true, ite_false,
    alignment, ne_eq, not_true_eq_false, executable, Bool.not_true, word]
  have exactDecode := congrArg (fun codes : List (Option Instr) => codes[i.val]!) decoded_image
  simpa [getElem!_pos, show i.val < words.length from i.isLt,
    show i.val < instructions.length from i.isLt] using exactDecode

theorem Preserves.refl (s : State) : Preserves s s := ⟨rfl, fun _ _ _ _ _ _ => rfl⟩

theorem Preserves.trans {a b c : State} (ab : Preserves a b) (bc : Preserves b c) : Preserves a c :=
  ⟨bc.ambient.trans ab.ambient, fun i h0 h2 h3 h4 h5 =>
    (bc.registers i h0 h2 h3 h4 h5).trans (ab.registers i h0 h2 h3 h4 h5)⟩

theorem Preserves.memory {a b : State} (pres : Preserves a b) : b.mem = a.mem := by
  have eq := congrArg State.mem pres.ambient
  exact eq

theorem Preserves.stack {a b : State} (pres : Preserves a b) : b.sp = a.sp := by
  have eq := congrArg State.sp pres.ambient
  exact eq

theorem Preserves.running {a b : State} (pres : Preserves a b) (live : a.status = .Running) :
    b.status = .Running := by
  have eq := congrArg State.status pres.ambient
  exact eq.trans live

@[local simp] private theorem write_pc (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).pc = s.pc := rfl

private def SetAt (s : State) (register : BitVec 5) (value addr : Address) : State :=
  (s.writeReg64 (.gpr register) value).setPC addr

private theorem preserves_set {s : State} {v pc : Address} {register : BitVec 5}
    (allowed : register = 0#5 ∨ register = 2#5 ∨ register = 3#5 ∨ register = 4#5 ∨ register = 5#5) :
    Preserves s (SetAt s register v pc) := by
  rcases allowed with rfl | rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩
  all_goals
    intro i h0 h2 h3 h4 h5
    simp [SetAt, State.writeReg64, State.setPC, RegFile.read, RegFile.write, h0, h2, h3, h4, h5]

private theorem preserves_branch (s : State) (pc : Address) : Preserves s (s.setPC pc) :=
  ⟨rfl, fun _ _ _ _ _ _ => rfl⟩

private theorem preserves_cmp (s : State) (ps : PState) (pc : Address) :
    Preserves s ((s.setPState ps).setPC pc) :=
  ⟨rfl, fun _ _ _ _ _ _ => rfl⟩

theorem Retires.trans {base : Address} {a b c : State} {xs ys : List Access}
    (first : Retires base a xs b) (second : Retires base b ys c) : Retires base a (xs ++ ys) c := by
  induction first with
  | done => exact second
  | next i live fetched inside step preserves tail ih =>
    exact .next i live fetched inside step preserves (ih second)

theorem Retires.preserves {base : Address} {a b : State} {trace : List Access}
    (run : Retires base a trace b) : Preserves a b := by
  induction run with
  | done => exact .refl _
  | next _ _ _ _ _ frame _ ih => exact frame.trans ih

private theorem retire_at {base : Address} {s t : State} {event : Access}
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running) (i : Fin 16)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (observation : observe instructions[i.val]! s = event)
    (frame : Preserves s t) (step : (program base).evalInst instructions[i.val]! s = t) :
    Retires base s [event] t := by
  have fetch := fetch_at loaded i
  rw [← pc] at fetch
  have member : instructions[i.val]! ∈ instructions := by
    rw [getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)]
    exact List.getElem_mem i.isLt
  rw [← observation]
  exact .next _ live fetch member step frame (.done _)

private theorem rev_xor (a b : BitVec 64) : rev64 (a ^^^ b) = rev64 a ^^^ rev64 b := by
  simp only [rev64, BitVec.extractLsb'_xor]
  repeat rw [BitVec.xor_append]

private theorem leading_width {w : Nat} (value : BitVec w) :
    countLeadingZeros value = w - bitLength value := by
  have widthEq (k : Nat) (hk : k ≤ w) :
      countLeadingZeros.loop value k = w - bitLengthUpTo value k := by
    induction k with
    | zero => simp [countLeadingZeros.loop, bitLengthUpTo]
    | succ k ih =>
      simp only [countLeadingZeros.loop, bitLengthUpTo]
      split
      · omega
      · exact ih (by omega)
  exact widthEq w (by omega)

private theorem subtract (a b : BitVec 64) : (evalAddSub .W64 .SUB a b none).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

private theorem add (a b : BitVec 64) : (evalAddSub .W64 .ADD a b none).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

theorem wordDistance_reference (m : Memory) (a b : Address) :
    wordDistance (roundWord m a b) 0 4 = reference (readNodeId m a) (readNodeId m b) := by
  rw [reference_as_bits]
  unfold readNodeId
  rw [BitVec.xor_append, BitVec.xor_append, BitVec.xor_append]
  simp only [bitLength_append]
  rcases (Classical.em (roundWord m a b 0 = 0#64)) with h0 | h0
  · rcases (Classical.em (roundWord m a b 1 = 0#64)) with h1 | h1
    · rcases (Classical.em (roundWord m a b 2 = 0#64)) with h2 | h2
      · rcases (Classical.em (roundWord m a b 3 = 0#64)) with h3 | h3 <;>
          simp [roundWord] at h0 h1 h2 h3
        all_goals simp [wordDistance, h0, h1, h2, h3, roundWord]
        exact ((bitLength_zero_iff (0#64)).mpr rfl).symm
      · simp [roundWord] at h0 h1 h2
        simp [wordDistance, roundWord, h0, h1, h2]
    · simp [roundWord] at h0 h1
      simp [wordDistance, roundWord, h0, h1]
  · simp [roundWord] at h0
    simp [wordDistance, roundWord, h0]


private theorem scan {base a b : Address} {s : State} {i : Nat}
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running) (pc : s.pc = base + 8)
    (left : s.readReg64 (.gpr 0#5) = a) (right : s.readReg64 (.gpr 1#5) = b)
    (index : s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (8 * i))
    (readLeft : s.mem.canRead (a + BitVec.ofNat 64 (8 * i)) 8 = true)
    (readRight : s.mem.canRead (b + BitVec.ofNat 64 (8 * i)) 8 = true) :
    ∃ t, Retires base s (scanTrace base a b i) t ∧
      t.readReg64 (.gpr 2#5) = roundWord s.mem a b i ∧
      t.pc = (if roundWord s.mem a b i = 0#64 then base + 28 else base + 52) ∧
      t.readReg64 (.gpr 0#5) = a ∧ t.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (8 * i) ∧
      t.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 4#5) := by
  let offset := BitVec.ofNat 64 (8 * i)
  let x := s.mem.read64 (a + offset)
  let y := s.mem.read64 (b + offset)
  let word := roundWord s.mem a b i
  let s1 := SetAt s 2 x (base + 12)
  let s2 := SetAt s1 3 y (base + 16)
  let s3 := SetAt s2 2 (x ^^^ y) (base + 20)
  let s4 := SetAt s3 2 word (base + 24)
  let t := s4.setPC (if word = 0#64 then base + 28 else base + 52)
  have f1 : Preserves s s1 := preserves_set (Or.inr (Or.inl rfl))
  have f2 : Preserves s1 s2 := preserves_set (Or.inr (Or.inr (Or.inl rfl)))
  have f3 : Preserves s2 s3 := preserves_set (Or.inr (Or.inl rfl))
  have f4 : Preserves s3 s4 := preserves_set (Or.inr (Or.inl rfl))
  have p2 : s1.readReg64 (.gpr 1#5) = b := by
    simpa [State.readReg64] using (f1.registers 1 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans (show s.regs.read 1 = b from right)
  have o2 : s1.readReg64 (.gpr 5#5) = offset := by
    simpa [s1, SetAt, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write] using index
  have r1 : Retires base s [(base + 8, some (a + offset, 8))] s1 := by
    refine retire_at loaded live ⟨2, by decide⟩ pc ?_ f1 ?_
    · change (s.pc, some ((evalAddrMode s (.RegOffset (.gpr 0#5) (.gpr 5#5) .UXTX 0)).1, 8)) = _
      simp [evalAddrMode, extendVal, shift64, pc, left, index, offset]
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 2#5)
        (.RegOffset (.gpr 0#5) (.gpr 5#5) .UXTX 0)) s = s1
      simp [Program.evalInst, execInstWithSvc, evalAddrMode, extendVal, shift64, left, index, offset,
        checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, readLeft, MemWidth.bytes,
        Memory.readSized, State.writeReg, State.advancePC, State.setPC, SetAt, s1, x, pc,
        BitVec.add_assoc]
  have r2 : Retires base s1 [(base + 12, some (b + offset, 8))] s2 := by
    refine retire_at (f1.memory ▸ loaded) (f1.running live) ⟨3, by decide⟩ rfl ?_ f2 ?_
    · change (base + 12, some ((evalAddrMode s1 (.RegOffset (.gpr 1#5) (.gpr 5#5) .UXTX 0)).1, 8)) = _
      simp [evalAddrMode, extendVal, shift64, p2, o2]
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 3#5)
        (.RegOffset (.gpr 1#5) (.gpr 5#5) .UXTX 0)) s1 = s2
      have pc1 : s1.pc = base + 12 := rfl
      simp [Program.evalInst, execInstWithSvc, evalAddrMode, extendVal, shift64, p2, o2, f1.memory, offset,
        checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, readRight, MemWidth.bytes,
        Memory.readSized, State.writeReg, State.advancePC, State.setPC, SetAt, s2, y, pc1,
        BitVec.add_assoc]
  have r3 : Retires base s2 [(base + 16, none)] s3 := by
    have frame := f1.trans f2
    refine retire_at (frame.memory ▸ loaded) (frame.running live) ⟨4, by decide⟩ rfl rfl f3 ?_
    change (program base).evalInst (.logicalShift .W64 .EOR (.gpr 2#5) (.gpr 2#5) (.gpr 3#5) .LSL 0)
      s2 = s3
    simp [Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64, State.readReg, State.writeReg,
      State.advancePC, State.setPC, SetAt, s1, s2, s3, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc]
  have r4 : Retires base s3 [(base + 20, none)] s4 := by
    have frame := (f1.trans f2).trans f3
    refine retire_at (frame.memory ▸ loaded) (frame.running live) ⟨5, by decide⟩ rfl rfl f4 ?_
    change (program base).evalInst (.dataProc1 .W64 .REV (.gpr 2#5) (.gpr 2#5)) s3 = s4
    simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, State.advancePC,
      State.setPC, SetAt, s3, s4, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      BitVec.add_assoc, word, roundWord, idWord, x, y, offset, rev_xor]
  have r5 : Retires base s4 [(base + 24, none)] t := by
    have frame := ((f1.trans f2).trans f3).trans f4
    refine retire_at (frame.memory ▸ loaded) (frame.running live) ⟨6, by decide⟩ rfl rfl
      (preserves_branch _ _) ?_
    change (program base).evalInst (.cbz .W64 true (.gpr 2#5) 28) s4 = t
    by_cases hz : word = 0#64 <;>
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.advancePC, State.setPC,
        SetAt, s4, t, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
        BitVec.add_assoc, hz]
  refine ⟨t, r1.trans (r2.trans (r3.trans (r4.trans r5))), rfl, rfl, ?_, ?_, ?_⟩
  · simpa [t, s4, s3, s2, s1, SetAt, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write] using left
  · simpa [t, s4, s3, s2, s1, SetAt, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write] using index
  · rfl

private theorem miss {base : Address} {s : State} {i : Nat}
    (small : i < 4) (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (pc : s.pc = base + 28) (index : s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (8 * i)) :
    ∃ t, Retires base s (missTrace base) t ∧
      t.pc = (if i + 1 < 4 then base + 8 else base + 44) ∧
      t.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (8 * (i + 1)) ∧
      t.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 4#5) - 64 ∧
      t.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) := by
  let off := BitVec.ofNat 64 (8 * (i + 1))
  let s1 := SetAt s 4 (s.readReg64 (.gpr 4#5) - 64) (base + 32)
  let s2 := SetAt s1 5 off (base + 36)
  let flags := (AddWithCarry64 off (~~~(32#64)) true).2
  let s3 := (s2.setPState flags).setPC (base + 40)
  let t := s3.setPC (if i + 1 < 4 then base + 8 else base + 44)
  have f1 : Preserves s s1 := preserves_set (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have f2 : Preserves s1 s2 := preserves_set (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have f3 : Preserves s2 s3 := preserves_cmp _ _ _
  have r1 : Retires base s [(base + 28, none)] s1 := by
    refine retire_at loaded live ⟨7, by decide⟩ pc ?_ f1 ?_
    · change (s.pc, none) = _
      rw [pc]
    · change (program base).evalInst (.addSubImm .W64 .SUB (.gpr 4#5) (.gpr 4#5) 64 false) s = s1
      have arithmetic := subtract (s.readReg64 (.gpr 4#5)) 64
      change (AddWithCarry64 (s.readReg64 (.gpr 4#5)) (18446744073709551551#64) true).1 = _ at arithmetic
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, State.advancePC,
        State.setPC, SetAt, s1, pc, BitVec.add_assoc, evalAddSub, arithmetic]
  have r2 : Retires base s1 [(base + 32, none)] s2 := by
    refine retire_at (f1.memory ▸ loaded) (f1.running live) ⟨8, by decide⟩ rfl rfl f2 ?_
    change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 5#5) (.gpr 5#5) 8 false) s1 = s2
    have keep : s1.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (8 * i) := by
      simpa [s1, SetAt, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
        using index
    have arithmetic := add (BitVec.ofNat 64 (8 * i)) 8
    change (AddWithCarry64 (BitVec.ofNat 64 (8 * i)) (8#64) false).1 = _ at arithmetic
    have next : BitVec.ofNat 64 (8 * i) + 8#64 = off := by
      rw [show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      simp [off, Nat.mul_add]
    have pc1 : s1.pc = base + 32 := rfl
    simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, State.advancePC,
      State.setPC, SetAt, s2, keep, pc1, BitVec.add_assoc, evalAddSub, arithmetic, next]
  have r3 : Retires base s2 [(base + 36, none)] s3 := by
    have frame := f1.trans f2
    refine retire_at (frame.memory ▸ loaded) (frame.running live) ⟨9, by decide⟩ rfl rfl f3 ?_
    change (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 5#5) 32 false) s2 = s3
    have pc2 : s2.pc = base + 36 := rfl
    have idx2 : s2.readReg64 (.gpr 5#5) = off := rfl
    simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, State.advancePC,
      State.setPC, State.setPState, State.writeReg64, s3, idx2, pc2, BitVec.add_assoc, evalAddSub,
      flags]
  have r4 : Retires base s3 [(base + 40, none)] t := by
    have frame := (f1.trans f2).trans f3
    refine retire_at (frame.memory ▸ loaded) (frame.running live) ⟨10, by decide⟩ rfl rfl
      (preserves_branch _ _) ?_
    change (program base).evalInst (.bCond .CC 0xffffffffffffffe0) s3 = t
    have branch : ConditionHolds .CC flags = decide (i + 1 < 4) := by
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;> decide +kernel
    have ps3 : s3.pstate = flags := rfl
    have pc3 : s3.pc = base + 40 := rfl
    by_cases room : i + 1 < 4 <;>
      simp [Program.evalInst, execInstWithSvc, State.advancePC, State.setPC, t,
        ps3, pc3, BitVec.add_assoc, branch, room]
  exact ⟨t, r1.trans (r2.trans (r3.trans r4)), rfl, rfl, rfl, rfl⟩


private theorem finish {base : Address} {s : State} {word : BitVec 64} {n : Nat}
    (small : n < 4) (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (pc : s.pc = base + 52) (wordReg : s.readReg64 (.gpr 2#5) = word)
    (widthReg : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (64 * (n + 1))) :
    ∃ t, Retires base s (hitTrace base) t ∧ t.pc = continuation s ∧
      t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (64 * n + bitLength word) := by
  let zeros := BitVec.ofNat 64 (countLeadingZeros word)
  let s1 := SetAt s 2 zeros (base + 56)
  let res := BitVec.ofNat 64 (64 * n + bitLength word)
  let s2 := SetAt s1 0 res (base + 60)
  let t := s2.setPC (continuation s)
  have f1 : Preserves s s1 := preserves_set (Or.inr (Or.inl rfl))
  have f2 : Preserves s1 s2 := preserves_set (Or.inl rfl)
  have r1 : Retires base s [(base + 52, none)] s1 := by
    refine retire_at loaded live ⟨13, by decide⟩ pc ?_ f1 ?_
    · change (s.pc, none) = _
      rw [pc]
    · change (program base).evalInst (.dataProc1 .W64 .CLZ (.gpr 2#5) (.gpr 2#5)) s = s1
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, State.advancePC,
        State.setPC, SetAt, s1, zeros, wordReg, pc, BitVec.add_assoc]
  have r2 : Retires base s1 [(base + 56, none)] s2 := by
    refine retire_at (f1.memory ▸ loaded) (f1.running live) ⟨14, by decide⟩ rfl rfl f2 ?_
    change (program base).evalInst (.addSubShift .W64 .SUB (.gpr 0#5) (.gpr 4#5) (.gpr 2#5)
      .LSL 0) s1 = s2
    have width1 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (64 * (n + 1)) := by
      simpa [s1, SetAt, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
        using widthReg
    have zeros1 : s1.readReg64 (.gpr 2#5) = zeros := rfl
    have math : BitVec.ofNat 64 (64 * (n + 1)) - zeros = res := by
      dsimp [zeros, res]
      rw [leading_width, BitVec.ofNat_sub_ofNat_of_le]
      · congr 1
        have bound := bitLength_bound word 64
        change bitLength word ≤ 64 at bound
        omega
      · omega
      · omega
    have arithmetic := subtract (BitVec.ofNat 64 (64 * (n + 1))) zeros
    change (AddWithCarry64 (BitVec.ofNat 64 (64 * (n + 1))) (~~~zeros) true).1 = _ at arithmetic
    have pc1 : s1.pc = base + 56 := rfl
    simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, State.advancePC,
      State.setPC, SetAt, s2, width1, zeros1, pc1, BitVec.add_assoc, evalAddSub, arithmetic, math,
      shiftVal, shift64]
  have r3 : Retires base s2 [(base + 60, none)] t := by
    have frame := f1.trans f2
    refine retire_at (frame.memory ▸ loaded) (frame.running live) ⟨15, by decide⟩ rfl rfl
      (preserves_branch _ _) ?_
    rfl
  exact ⟨t, r1.trans (r2.trans r3), rfl, rfl⟩

private theorem finishZero {base : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running) (pc : s.pc = base + 44) :
    ∃ t, Retires base s (zeroTrace base) t ∧ t.pc = continuation s ∧
      t.readReg64 (.gpr 0#5) = 0 := by
  let s1 := SetAt s 0 0 (base + 48)
  let t := s1.setPC (continuation s)
  have f1 : Preserves s s1 := preserves_set (Or.inl rfl)
  have r1 : Retires base s [(base + 44, none)] s1 := by
    refine retire_at loaded live ⟨11, by decide⟩ pc ?_ f1 ?_
    · change (s.pc, none) = _
      rw [pc]
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0#5) 0 0) s = s1
      simp [Program.evalInst, execInstWithSvc, State.writeReg, State.advancePC, State.setPC,
        SetAt, s1, pc, BitVec.add_assoc]
  have r2 : Retires base s1 [(base + 48, none)] t := by
    refine retire_at (f1.memory ▸ loaded) (f1.running live) ⟨12, by decide⟩ rfl rfl
      (preserves_branch _ _) ?_
    rfl
  exact ⟨t, r1.trans r2, rfl, rfl⟩

theorem Preserves.continuation {s t : State} (frame : Preserves s t) :
    continuation t = continuation s := by
  simpa [continuation, State.readReg64] using
    frame.registers 30 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem loop {base a b : Address} {n i : Nat} {s : State}
    (rounds : i + n = 4)
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (pc : s.pc = (if n = 0 then base + 44 else base + 8))
    (left : s.readReg64 (.gpr 0#5) = a) (right : s.readReg64 (.gpr 1#5) = b)
    (index : s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (8 * i))
    (width : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (64 * n))
    (readLeft : ∀ j < 4, s.mem.canRead (a + BitVec.ofNat 64 (8 * j)) 8 = true)
    (readRight : ∀ j < 4, s.mem.canRead (b + BitVec.ofNat 64 (8 * j)) 8 = true) :
    ∃ t, Retires base s (loopTrace base a b (roundWord s.mem a b) i n) t ∧
      t.pc = continuation s ∧
      t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (wordDistance (roundWord s.mem a b) i n) := by
  induction n generalizing s i with
  | zero => exact finishZero loaded live pc
  | succ n ih =>
    have room : i < 4 := by omega
    have nextPC : s.pc = base + 8 := by simpa using pc
    obtain ⟨u, scanned, word, upc, uleft, uidx, uw⟩ :=
      scan loaded live nextPC left right index (readLeft i room) (readRight i room)
    have sf := scanned.preserves
    have loadedU : ImageLoaded base u.mem := sf.memory ▸ loaded
    have liveU := sf.running live
    by_cases hit : roundWord s.mem a b i = 0#64
    · have missPC : u.pc = base + 28 := by simpa [hit] using upc
      obtain ⟨v, missed, vpc, vidx, vw, vleft⟩ := miss room loadedU liveU missPC uidx
      have vf := scanned.preserves.trans missed.preserves
      have hpc : v.pc = (if n = 0 then base + 44 else base + 8) := by
        rw [vpc]
        by_cases hn : n = 0
        · rw [if_pos hn, if_neg (by omega : ¬ i + 1 < 4)]
        · rw [if_neg hn, if_pos (by omega : i + 1 < 4)]
      have widthV : v.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (64 * n) := by
        rw [vw, uw, width]
        exact BitVec.ofNat_sub_ofNat_of_le (64 * (n + 1)) 64 (by decide) (by omega)
      have rightV : v.readReg64 (.gpr 1#5) = b := by
        simpa [State.readReg64] using
          (vf.registers 1 (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans (show s.regs.read 1 = b from right)
      obtain ⟨t, rest, ret, answer⟩ := ih (s := v) (i := i+1) (by omega)
        (vf.memory ▸ loaded) (vf.running live) hpc (vleft.trans uleft) rightV vidx widthV
        (vf.memory ▸ readLeft) (vf.memory ▸ readRight)
      refine ⟨t, ?_, ret.trans vf.continuation, ?_⟩
      · rw [vf.memory] at rest
        simpa only [loopTrace, hit, if_true] using scanned.trans (missed.trans rest)
      · simpa only [wordDistance, hit, if_true, vf.memory] using answer
    · have hitPC : u.pc = base + 52 := by simpa [hit] using upc
      obtain ⟨t, tail, ret, result⟩ := finish (by omega : n < 4) loadedU liveU hitPC word (uw.trans width)
      refine ⟨t, ?_, ret.trans sf.continuation, ?_⟩
      · simpa only [loopTrace, hit, if_false] using scanned.trans tail
      · simpa only [wordDistance, hit, if_false] using result

theorem replay {s : State} (entry : Entry s) :
    ∃ t, Retires s.pc s (callTrace s) t ∧ t.pc = continuation s ∧
      t.readReg64 (.gpr 0#5) =
        BitVec.ofNat 64 (reference (readNodeId s.mem (leftBuffer s).base)
          (readNodeId s.mem (rightBuffer s).base)) := by
  let s1 := SetAt s 4 256 (s.pc + 4)
  let s2 := SetAt s1 5 0 (s.pc + 8)
  have f1 : Preserves s s1 := preserves_set (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have f2 : Preserves s1 s2 := preserves_set (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have frame := f1.trans f2
  have step1 : Retires s.pc s [(s.pc, none)] s1 := by
    refine retire_at entry.loaded entry.live ⟨0, by decide⟩ (BitVec.add_zero _).symm rfl f1 ?_
    rfl
  have step2 : Retires s.pc s1 [(s.pc + 4, none)] s2 := by
    refine retire_at (f1.memory ▸ entry.loaded) (f1.running entry.live) ⟨1, by decide⟩ rfl rfl f2 ?_
    change (program s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 5#5) 0 0) s1 = s2
    have pc1 : s1.pc = s.pc + 4 := rfl
    simp [Program.evalInst, execInstWithSvc, State.writeReg, State.advancePC, State.setPC,
      s2, SetAt, pc1, BitVec.add_assoc]
  obtain ⟨t, run, pc, result⟩ := loop (s := s2) (n := 4) (i := 0) (base := s.pc)
    (a := (leftBuffer s).base) (b := (rightBuffer s).base) rfl
    (frame.memory ▸ entry.loaded) (frame.running entry.live) rfl rfl rfl rfl rfl
    (frame.memory ▸ entry.leftReadable) (frame.memory ▸ entry.rightReadable)
  rw [frame.memory] at result run
  exact ⟨t, step1.trans (step2.trans run), pc.trans frame.continuation,
    (wordDistance_reference _ _ _) ▸ result⟩

end Discv5.LogDistance.ARM64
