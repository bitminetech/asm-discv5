import Models.Discv5LoadBEARM64
import Proofs.Discv5LoadBE

namespace Discv5.LoadBE.ARM64

open Arm64

theorem decode_image : words.map decode = instructions.map some := by
  decide +kernel

/-- Each observation records the instruction fetch and any data-byte read.
The eight decoded instructions contain no other memory-accessing operation. -/
abbrev Access := BitVec 64 × Option (BitVec 64)

def observe (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .ldr _ _ _ _ mode => some (evalAddrMode s mode).1
    | _ => none)

inductive ObservedStep (program : Program) : State → State → Access → Prop
  | exec {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : program.fetchMem s.mem s.pc = some i) (inBody : i ∈ instructions)
      (preserved : (program.evalInst i s).mem = s.mem ∧ (program.evalInst i s).sp = s.sp) :
      ObservedStep program s (program.evalInst i s) (observe s i)

theorem ObservedStep.toStep {program : Program} {s t : State} {access : Access}
    (step : ObservedStep program s t access) : Step program s t := by
  cases step with
  | exec running fetched _ _ => exact .exec running fetched

theorem ObservedStep.sameMemoryAndStack {program : Program} {s t : State} {access : Access}
    (step : ObservedStep program s t access) : t.mem = s.mem ∧ t.sp = s.sp := by
  cases step with
  | exec _ _ _ preserved => exact preserved

inductive Retires (program : Program) : List Access → State → State → Prop
  | done (state) : Retires program [] state state
  | next {access trace initial after final} :
      ObservedStep program initial after access → Retires program trace after final →
      Retires program (access :: trace) initial final

theorem Retires.trans {p : Program} {a b c : State} {xs ys : List Access} :
    Retires p xs a b → Retires p ys b c → Retires p (xs ++ ys) a c := by
  intro first second
  induction first with
  | done => exact second
  | next step tail ih => exact .next step (ih second)

theorem Retires.toSteps {p : Program} {a b : State} {trace : List Access}
    (run : Retires p trace a b) : Steps p a b := by
  induction run with
  | done => exact .refl _
  | next step tail ih => exact .step step.toStep ih

private theorem noHooks (base pc : BitVec 64) : (program base).externAt? pc = none := rfl

theorem step_deterministic (base : BitVec 64) {initial left right : State}
    (first : Step (program base) initial left) (second : Step (program base) initial right) :
    left = right := by
  cases first <;> cases second <;> simp_all [noHooks]

theorem replay_deterministic (base : BitVec 64) {xs ys : List Access} {initial left right : State}
    (first : Retires (program base) xs initial left)
    (second : Retires (program base) ys initial right) (sameLength : xs.length = ys.length) :
    left = right ∧ xs = ys := by
  induction first generalizing ys right with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next => simp at sameLength
  | next step rest ih =>
    cases second with
    | done => simp at sameLength
    | next otherStep otherRest =>
      cases step with
      | exec _ firstFetch _ _ =>
        cases otherStep with
        | exec _ secondFetch _ _ =>
          cases Option.some.inj (firstFetch.symm.trans secondFetch)
          obtain ⟨rfl, rfl⟩ := ih otherRest (by simpa using sameLength)
          exact ⟨rfl, rfl⟩

private def roundTrace (base pointer : BitVec 64) : List Access :=
  [(base + 4, none), (base + 8, some pointer), (base + 12, none),
   (base + 16, none), (base + 20, none)]

private def returnTrace (base : BitVec 64) : List Access :=
  [(base + 4, none), (base + 24, none), (base + 28, none)]

/-- The complete sequence of fetched addresses and byte reads depends only on public inputs. -/
private def loopTrace (base pointer : BitVec 64) : Nat → List Access
  | 0 => returnTrace base
  | n + 1 => roundTrace base pointer ++ loopTrace base (pointer + 1) n

/-- Fetch and input-byte observations over the entire call, including initialization. -/
def callTrace (base pointer : BitVec 64) (n : Nat) : List Access :=
  (base, none) :: loopTrace base pointer n

private theorem loopTrace_length (base pointer : BitVec 64) (n : Nat) :
    (loopTrace base pointer n).length = 5 * n + 3 := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih =>
    simp [loopTrace, roundTrace, ih]
    omega

theorem callTrace_length (base pointer : BitVec 64) (n : Nat) :
    (callTrace base pointer n).length = 5 * n + 4 := by
  simp [callTrace, loopTrace_length]

private theorem loopReads (base pointer : BitVec 64) (n : Nat) :
    (loopTrace base pointer n).filterMap Prod.snd =
      (List.range n).map (fun i => pointer + BitVec.ofNat 64 i) := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih =>
    rw [loopTrace, List.filterMap_append, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, BitVec.add_zero]
    change pointer :: (List.range n).map (fun i => pointer + 1 + BitVec.ofNat 64 i) =
      pointer :: (List.range n).map (fun i => pointer + BitVec.ofNat 64 (i + 1))
    congr 1
    apply List.map_congr_left
    intro i _
    simp [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]

theorem callTrace_reads (base pointer : BitVec 64) (n : Nat) :
    (callTrace base pointer n).filterMap Prod.snd =
      (List.range n).map (fun i => pointer + BitVec.ofNat 64 i) :=
  loopReads base pointer n

private theorem fetch {base : BitVec 64} {memory : Memory} (image : ImageLoaded base memory)
    (index : Fin 8) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * index.val)) =
      some instructions[index.val]! := by
  obtain ⟨aligned, executable, word⟩ := image index
  have unhooked (pc : BitVec 64) : (program base).externAt? pc = none := rfl
  simp only [Program.fetchMem, unhooked, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_eq, not_true_eq_false, executable, Bool.not_true, word]
  have idx := congrArg (fun codes : List (Option Instr) => codes[index.val]!) decode_image
  have validWords : index.val < words.length := index.isLt
  have validInstrs : index.val < instructions.length := index.isLt
  simpa [getElem!_pos, validWords, validInstrs] using idx

private theorem atInst {base : BitVec 64} {s t : State} {access : Access}
    (image : ImageLoaded base s.mem) (running : s.status = .Running)
    (index : Fin 8) (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (observation : observe s instructions[index.val]! = access)
    (preserved : t.mem = s.mem ∧ t.sp = s.sp)
    (result : (program base).evalInst instructions[index.val]! s = t) :
    ObservedStep (program base) s t access := by
  have fetched := fetch image index
  rw [← pc] at fetched
  rw [← result, ← observation]
  have valid : index.val < instructions.length := index.isLt
  have inBody : instructions[index.val]! ∈ instructions := by
    rw [getElem!_pos instructions index.val valid]
    exact List.getElem_mem valid
  exact .exec running fetched inBody (result.symm ▸ preserved)

private theorem initializeLoop {base : BitVec 64} {s : State} (image : ImageLoaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base) :
    ObservedStep (program base) s ((s.writeReg64 (.gpr 2) 0).setPC (base + 4)) (base, none) := by
  refine atInst image running 0 (by simpa using pc) ?_ ⟨rfl, rfl⟩ ?_
  · change (s.pc, none) = _
    rw [pc]
  change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 2) 0 0) s = _
  simp [Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
    State.writeReg, State.writeReg64, pc]

private theorem doneBranch {base : BitVec 64} {s : State} (image : ImageLoaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 4)
    (empty : s.readReg64 (.gpr 1) = 0) :
    Retires (program base) (returnTrace base) s
      ((s.writeReg64 (.gpr 0) (s.readReg64 (.gpr 2))).setPC (s.readReg64 (.gpr 30))) := by
  let exit := s.setPC (base + 24)
  let move := (exit.writeReg64 (.gpr 0) (s.readReg64 (.gpr 2))).setPC (base + 28)
  refine .next (after := exit) (atInst image running 1 pc (show (s.pc, none) = _ by rw [pc]) ⟨rfl, rfl⟩ ?_) ?_
  · change s.readReg64 (.gpr 1#5) = 0#64 at empty
    change (program base).evalInst (.cbz .W64 false (.gpr 1) 20) s = _
    simp [Program.evalInst, execInstWithSvc, State.readReg, empty, pc, exit,
      BitVec.add_assoc]
  refine .next (after := move) (atInst image running 6 rfl rfl ⟨rfl, rfl⟩ ?_) ?_
  · change (program base).evalInst (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 2) .LSL 0) exit = _
    simp [Program.evalInst, execInstWithSvc, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, State.advancePC, State.setPC, exit, move, evalLogical,
      shiftVal, shift64, BitVec.add_assoc]
  refine .next ?_ (.done _)
  refine atInst image running 7 rfl rfl ⟨rfl, rfl⟩ ?_
  change (program base).evalInst (.ret (.gpr 30)) move = _
  simp [Program.evalInst, execInstWithSvc, State.readReg64, State.writeReg64,
    State.setPC, RegFile.read, RegFile.write, exit, move]

private def loopRound (base : BitVec 64) (s : State) : State :=
  let address := s.readReg64 (.gpr 0)
  let byte := UInt8.ofBitVec (s.mem.read8 address)
  let loaded := (s.writeReg64 (.gpr 0) (address + 1)).writeReg64 (.gpr 3)
    (byte.toBitVec.zeroExtend 64)
  let combined := loaded.writeReg64 (.gpr 2) (appendByte (s.readReg64 (.gpr 2)) byte)
  (combined.writeReg64 (.gpr 1) (s.readReg64 (.gpr 1) - 1)).setPC (base + 4)

private theorem subtractOne (n : BitVec 64) :
    (evalAddSub .W64 .SUB n 1 none).1 = n - 1 := by
  simp only [evalAddSub, AddWithCarry64]
  bv_decide

private theorem nonemptyRound {base : BitVec 64} {s : State} (image : ImageLoaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 4)
    (nonempty : s.readReg64 (.gpr 1#5) ≠ 0#64)
    (readable : s.mem.canRead (s.readReg64 (.gpr 0#5)) 1 = true) :
    Retires (program base) (roundTrace base (s.readReg64 (.gpr 0))) s (loopRound base s) := by
  let address := s.readReg64 (.gpr 0)
  let byte := UInt8.ofBitVec (s.mem.read8 address)
  let test := s.setPC (base + 8)
  let load := ((test.writeReg64 (.gpr 0) (address + 1)).writeReg64 (.gpr 3)
    (byte.toBitVec.zeroExtend 64)).setPC (base + 12)
  let combine := (load.writeReg64 (.gpr 2) (appendByte (s.readReg64 (.gpr 2)) byte)).setPC (base + 16)
  let decrease := (combine.writeReg64 (.gpr 1) (s.readReg64 (.gpr 1) - 1)).setPC (base + 20)
  refine .next (after := test) (atInst image running 1 pc (show (s.pc, none) = _ by rw [pc]) ⟨rfl, rfl⟩ ?_) ?_
  · change (program base).evalInst (.cbz .W64 false (.gpr 1) 20) s = _
    simp [Program.evalInst, execInstWithSvc, State.readReg, nonempty, test, pc, State.advancePC,
      State.setPC, BitVec.add_assoc]
  refine .next (after := load) (atInst image running 2 rfl rfl ⟨rfl, rfl⟩ ?_) ?_
  · change (program base).evalInst (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 0) 1)) test = _
    change s.mem.canRead (s.regs.read 0#5) 1 = true at readable
    simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, MemWidth.bytes, Memory.readSized, readable, State.readReg64,
      State.writeReg, State.writeReg64, State.advancePC, State.setPC, test, load, address, byte,
      BitVec.add_assoc]
  refine .next (after := combine) (atInst image running 3 rfl rfl ⟨rfl, rfl⟩ ?_) ?_
  · change (program base).evalInst (.logicalShift .W64 .ORR (.gpr 2) (.gpr 3) (.gpr 2) .LSL 8) load = _
    simp [Program.evalInst, execInstWithSvc, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, RegFile.read, RegFile.write, State.advancePC, State.setPC, load, test,
      combine, evalLogical, shiftVal, shift64, appendByte, BitVec.or_comm, BitVec.add_assoc]
  refine .next (after := decrease) (atInst image running 4 rfl rfl ⟨rfl, rfl⟩ ?_) ?_
  · change (program base).evalInst (.addSubImm .W64 .SUB (.gpr 1) (.gpr 1) 1 false) combine = _
    have dec : (evalAddSub .W64 .SUB (s.regs.regs 1#5) 1#64 none) =
        (s.regs.regs 1#5 - 1, none) := by
      have h := subtractOne (s.regs.regs 1#5)
      exact Prod.ext h rfl
    simp [Program.evalInst, execInstWithSvc, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, RegFile.read, RegFile.write, State.advancePC, State.setPC, load, test,
      combine, decrease, dec, BitVec.add_assoc]
  refine .next ?_ (.done _)
  refine atInst image running 5 rfl rfl ⟨rfl, rfl⟩ ?_
  change (program base).evalInst (.b 0xfffffffffffffff0) decrease = _
  simp [Program.evalInst, execInstWithSvc, State.setPC, decrease, combine, load, test,
    address, byte, loopRound, State.writeReg64, BitVec.add_assoc]

/-- Bytes from the caller's input extent, in increasing address order. -/
def inputBytes (memory : Memory) (pointer : BitVec 64) : Nat → List UInt8
  | 0 => []
  | n + 1 => UInt8.ofBitVec (memory.read8 pointer) :: inputBytes memory (pointer + 1) n

private theorem inputBytes_length (memory : Memory) (pointer : BitVec 64) (n : Nat) :
    (inputBytes memory pointer n).length = n := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih => simp [inputBytes, ih]

/-- All caller-granted data bytes must be readable. There is no readable-byte obligation for an
empty input. -/
def Readable (memory : Memory) (pointer : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, memory.canRead (pointer + BitVec.ofNat 64 i) 1 = true

private theorem readHead {memory : Memory} {pointer : BitVec 64} {n : Nat}
    (readable : Readable memory pointer (n + 1)) : memory.canRead pointer 1 = true := by
  simpa using readable 0 (by omega)

private theorem readTail {memory : Memory} {pointer : BitVec 64} {n : Nat}
    (readable : Readable memory pointer (n + 1)) : Readable memory (pointer + 1) n := by
  intro i hi
  have h := readable (1 + i) (by omega)
  simpa [BitVec.ofNat_add, BitVec.add_assoc] using h

private def ambient (state : State) : State :=
  { state with regs := RegFile.empty, pc := 0 }

structure Preserves (initial final : State) : Prop where
  ambientEq : ambient final = ambient initial
  otherRegisters : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 3#5 →
    final.regs.read i = initial.regs.read i

theorem Preserves.trans {a b c : State} (first : Preserves a b) (second : Preserves b c) :
    Preserves a c :=
  ⟨second.ambientEq.trans first.ambientEq, fun i h0 h1 h2 h3 =>
    (second.otherRegisters i h0 h1 h2 h3).trans (first.otherRegisters i h0 h1 h2 h3)⟩

theorem Preserves.memory {a b : State} (h : Preserves a b) : b.mem = a.mem := by
  have result := congrArg State.mem h.ambientEq
  exact result

theorem Preserves.stack {a b : State} (h : Preserves a b) : b.sp = a.sp := by
  have result := congrArg State.sp h.ambientEq
  exact result

private theorem count_positive (n : Nat) (small : n + 1 ≤ 8) :
    BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
  intro h
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n + 1 < 2 ^ 64 by omega)] at hn
  change n + 1 = 0 at hn
  omega

private theorem count_previous (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1 = BitVec.ofNat 64 n := by
  change BitVec.ofNat 64 (n + 1) - 1#64 = _
  rw [BitVec.ofNat_sub_ofNat_of_le (w := 64) (n + 1) 1 (by decide) (by omega)]
  exact congrArg _ (by omega)

/-- Counted replay from the loop head, using only pinned model steps from executable memory. -/
private theorem runLoop (base : BitVec 64) (n : Nat) (s : State)
    (nSmall : n ≤ 8) (image : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 4) (count : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 n)
    (readable : Readable s.mem (s.readReg64 (.gpr 0#5)) n) :
    ∃ final, Retires (program base) (loopTrace base (s.readReg64 (.gpr 0#5)) n) s final ∧
      final.pc = s.readReg64 (.gpr 30#5) ∧
      final.readReg64 (.gpr 0#5) = accumulate (s.readReg64 (.gpr 2#5))
        (inputBytes s.mem (s.readReg64 (.gpr 0#5)) n) ∧ Preserves s final := by
  induction n generalizing s with
  | zero =>
    let final := (s.writeReg64 (.gpr 0) (s.readReg64 (.gpr 2))).setPC (s.readReg64 (.gpr 30))
    refine ⟨final, doneBranch image running pc count, rfl, ?_, ⟨rfl, ?_⟩⟩
    · simp [final, accumulate, inputBytes, State.setPC, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write]
    · intro i h0 _ _ _
      simp [final, State.setPC, State.writeReg64, RegFile.read, RegFile.write, h0]
  | succ n ih =>
    let after := loopRound base s
    have positive : s.readReg64 (.gpr 1#5) ≠ 0#64 := count ▸ count_positive n nSmall
    have round := nonemptyRound image running pc positive (readHead readable)
    have afterPointer : after.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) + 1 := by
      simp [after, loopRound, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    have afterCount : after.readReg64 (.gpr 1#5) = BitVec.ofNat 64 n := by
      change s.readReg64 (.gpr 1#5) - 1 = _
      rw [count, count_previous]
    have afterValue : after.readReg64 (.gpr 2#5) =
        appendByte (s.readReg64 (.gpr 2#5)) (UInt8.ofBitVec (s.mem.read8 (s.readReg64 (.gpr 0#5)))) := rfl
    have afterLink : after.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := rfl
    have afterReadable : Readable after.mem (after.readReg64 (.gpr 0#5)) n := by
      rw [afterPointer]
      exact readTail readable
    obtain ⟨final, tailRun, exit, result, tailPreserved⟩ :=
      ih after (by omega) image running rfl afterCount afterReadable
    have firstPreserved : Preserves s after := by
      refine ⟨rfl, ?_⟩
      intro i h0 h1 h2 h3
      simp [after, loopRound, State.setPC, State.writeReg64, RegFile.read, RegFile.write, h0, h1, h2, h3]
    refine ⟨final, ?_, exit.trans afterLink, ?_, firstPreserved.trans tailPreserved⟩
    · have joined := round.trans tailRun
      rw [afterPointer] at joined
      exact joined
    · rw [result, afterValue, afterPointer]
      rfl

/-- ARM64 model replay with reference result, exact retirement count, unchanged memory and
stack, and preservation of all machine state apart from PC and X0–X3. -/
theorem replay (initial : State) (n : Nat) (lengthLimit : n ≤ 8)
    (image : ImageLoaded initial.pc initial.mem) (running : initial.status = .Running)
    (count : initial.readReg64 (.gpr 1#5) = BitVec.ofNat 64 n)
    (readable : Readable initial.mem (initial.readReg64 (.gpr 0#5)) n) :
    ∃ final, Retires (program initial.pc) (callTrace initial.pc (initial.readReg64 (.gpr 0#5)) n) initial final ∧
      final.pc = initial.readReg64 (.gpr 30#5) ∧
      (final.readReg64 (.gpr 0#5)).toNat =
        reference (inputBytes initial.mem (initial.readReg64 (.gpr 0#5)) n) ∧
      Preserves initial final := by
  let start := (initial.writeReg64 (.gpr 2) 0).setPC (initial.pc + 4)
  have first := initializeLoop image running rfl
  have startPreserved : Preserves initial start := by
    refine ⟨rfl, ?_⟩
    intro i _ _ h2 _
    simp [start, State.setPC, State.writeReg64, RegFile.read, RegFile.write, h2]
  obtain ⟨final, loop, exit, result, preserved⟩ :=
    runLoop initial.pc n start lengthLimit image running rfl count readable
  refine ⟨final, .next first loop, exit, ?_, startPreserved.trans preserved⟩
  rw [result]
  change (accumulate 0 (inputBytes initial.mem (initial.readReg64 (.gpr 0#5)) n)).toNat = _
  apply accumulate_matches_reference
  rwa [inputBytes_length]

/-- The independent byte extent and callable machine requirements for an ARM64 invocation.
The caller supplies the readable mapping, aligned stack and valid link register. -/
structure CallEntry (initial : State) (n : Nat) : Prop where
  running : initial.status = .Running
  size : n ≤ 8
  count : initial.readReg64 (.gpr 1#5) = BitVec.ofNat 64 n
  image : ImageLoaded initial.pc initial.mem
  codeExtent : initial.pc.toNat + 32 ≤ 2 ^ 64
  inputExtent : (initial.readReg64 (.gpr 0#5)).toNat + n ≤ 2 ^ 64
  readable : Readable initial.mem (initial.readReg64 (.gpr 0#5)) n
  stackAligned : initial.sp.toNat % 16 = 0
  linkAligned : (initial.readReg64 (.gpr 30#5)).toNat % 4 = 0

/-- Address projection into ordinary natural-number intervals, under the caller's extent. -/
theorem trace_reads_within {base pointer : BitVec 64} {n : Nat}
    (extent : pointer.toNat + n ≤ 2 ^ 64) {addr : BitVec 64}
    (observed : addr ∈ (callTrace base pointer n).filterMap Prod.snd) :
    pointer.toNat ≤ addr.toNat ∧ addr.toNat < pointer.toNat + n := by
  rw [callTrace_reads] at observed
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp observed
  have bound := List.mem_range.mp hi
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show pointer.toNat + i < 2 ^ 64 by omega)]
  omega

theorem callable (initial : State) (n : Nat) (entry : CallEntry initial n) :
    let trace := callTrace initial.pc (initial.readReg64 (.gpr 0#5)) n
    ∃ final, Retires (program initial.pc) trace initial final ∧
      trace.length ≤ 44 ∧
      (∀ address ∈ trace.filterMap Prod.snd,
        (initial.readReg64 (.gpr 0#5)).toNat ≤ address.toNat ∧
        address.toNat < (initial.readReg64 (.gpr 0#5)).toNat + n) ∧
      final.pc = initial.readReg64 (.gpr 30#5) ∧
      (final.readReg64 (.gpr 0#5)).toNat =
        reference (inputBytes initial.mem (initial.readReg64 (.gpr 0#5)) n) ∧
      Preserves initial final := by
  obtain ⟨final, run, link, result, preserved⟩ :=
    replay initial n entry.size entry.image entry.running entry.count entry.readable
  have lengthLimit := entry.size
  refine ⟨final, run, ?_, fun _ h => trace_reads_within entry.inputExtent h, link, result, preserved⟩
  rw [callTrace_length]
  omega

/-- Any two completed calls at the same public length, entry address, and input pointer yield
the same instruction-fetch and data-read trace, regardless of the input contents. -/
theorem public_trace {left right leftFinal rightFinal : State} {n : Nat}
    {leftTrace rightTrace : List Access} (leftEntry : CallEntry left n) (rightEntry : CallEntry right n)
    (sameCode : left.pc = right.pc) (samePointer : left.readReg64 (.gpr 0#5) = right.readReg64 (.gpr 0#5))
    (leftRun : Retires (program left.pc) leftTrace left leftFinal)
    (rightRun : Retires (program right.pc) rightTrace right rightFinal)
    (leftCount : leftTrace.length = 5 * n + 4) (rightCount : rightTrace.length = 5 * n + 4) :
    leftTrace = rightTrace := by
  obtain ⟨_, leftExpected, _⟩ := callable left n leftEntry
  obtain ⟨_, rightExpected, _⟩ := callable right n rightEntry
  have leftEq := (replay_deterministic left.pc leftRun leftExpected (by rwa [callTrace_length])).2
  have rightEq := (replay_deterministic right.pc rightRun rightExpected (by rwa [callTrace_length])).2
  rw [leftEq, rightEq, sameCode, samePointer]

end Discv5.LoadBE.ARM64
