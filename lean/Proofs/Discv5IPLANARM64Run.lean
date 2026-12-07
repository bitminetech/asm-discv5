import Proofs.Discv5IPLANARM64Path
import Proofs.Discv5CopyARM64Memory

namespace Discv5.IPLAN.ARM64
open Arm64

structure Live (base stop : Addr) (s : State) : Prop where
  image : ImageLoaded base s.mem
  running : s.status = .Running
  continuation : ∀ index : Fin 53, base + BitVec.ofNat 64 (4 * index.val) ≠ stop

private theorem Live.keep {base stop : Addr} {s t : State} (live : Live base stop s)
    (same : kept t = kept s) : Live base stop t :=
  ⟨(congrArg State.mem same).symm ▸ live.image,
    (congrArg State.status same).trans live.running, live.continuation⟩

structure StepAt (base stop : Addr) (i : Fin 53) (s t : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)
  trace : Replay base stop s [observe s instructions[i.val]!] t
  kept : kept t = kept s
  readable : ReadGranted s instructions[i.val]!

theorem stepAt {base stop : Addr} {s t : State} (i : Fin 53)
    (live : Live base stop s) (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : ReadGranted s instructions[i.val]!) (effect : (program base).evalInst instructions[i.val]! s = t) :
    StepAt base stop i s t := by
  have member : instructions[i.val]! ∈ instructions := by
    rw [getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)]
    exact List.getElem_mem (by exact i.isLt)
  refine ⟨pc, ?_, ?_, grant⟩
  · rw [← effect]
    exact retire_at i live.image live.running (pc ▸ live.continuation i) pc
  · rw [← effect]
    exact leaf_frame base s _ member grant

private theorem neutral {s : State} {instruction : Instr}
    (noRead : (observe s instruction).read = none) : ReadGranted s instruction := by
  intro address width observed
  rw [noRead] at observed
  contradiction

private theorem load_readable_word (s : State) (dst src : BitVec 5) (off : Addr)
    (grant : s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true) :
    ReadGranted s (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) := by
  intro address width observed
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj observed)
  exact grant

private theorem load_readable_byte (s : State) (dst src : BitVec 5) (off : Addr)
    (grant : s.mem.canRead (s.readReg64 (.gpr src) + off) 1 = true) :
    ReadGranted s (.ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr src) off)) := by
  intro address width observed
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj observed)
  exact grant

def compared32 (s : State) (r : Reg) (imm : BitVec 32) : State :=
  (s.setPState (AddWithCarry32 (s.readReg32 r) (~~~imm) true).2).advancePC

theorem cmp32_effect (base : Addr) (s : State) (r : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W32 .SUBS .xzr r imm false) s =
      compared32 s r (imm.zeroExtend 32) := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, compared32, State.readReg]
  rfl

def AtSite (base : Addr) (event : Observation) : Prop :=
  ∃ i : Fin 53, event.pc = base + BitVec.ofNat 64 (4 * i.val) ∧ event.instruction = instructions[i.val]!

def TraceReads (trace : List Observation) (loans : List (Addr × Nat)) : Prop :=
  ∀ event ∈ trace, ∀ address width, event.read = some (address, width) → (address, width) ∈ loans

private theorem trace_nil (loans : List (Addr × Nat)) : TraceReads [] loans := by
  intro event member
  contradiction

private theorem trace_cons_none {event : Observation} {trace : List Observation} {loans : List (Addr × Nat)}
    (noRead : event.read = none) (tail : TraceReads trace loans) : TraceReads (event :: trace) loans := by
  intro e member a w touch
  rcases List.mem_cons.mp member with rfl | h
  · rw [noRead] at touch
    contradiction
  · exact tail _ h _ _ touch

private theorem trace_append {left right : List Observation} {loans : List (Addr × Nat)}
    (head : TraceReads left loans) (tail : TraceReads right loans) : TraceReads (left ++ right) loans := by
  intro e member a w touch
  rcases List.mem_append.mp member with h | h
  · exact head _ h _ _ touch
  · exact tail _ h _ _ touch

macro "register_reads" : tactic => `(tactic| repeat' first
  | exact trace_nil _
  | apply trace_append
  | (apply trace_cons_none; · rfl))

def slotPC (base : Addr) (i : Nat) : Addr := base + BitVec.ofNat 64 (4 * i)

structure Segment (base stop : Addr) (s t : State) (trace : List Observation) (slots : List Nat) : Prop where
  replay : Replay base stop s trace t
  keep : kept t = kept s
  pcs : trace.map Observation.pc = slots.map (slotPC base)
  sites : ∀ event ∈ trace, AtSite base event
  readable : ∀ event ∈ trace, ∀ address width, event.read = some (address, width) →
    s.mem.canRead address width = true

theorem Segment.trans {base stop : Addr} {a b c : State} {left right : List Observation}
    {front back : List Nat} (first : Segment base stop a b left front) (second : Segment base stop b c right back) :
    Segment base stop a c (left ++ right) (front ++ back) := by
  refine ⟨replay_append first.replay second.replay, second.keep.trans first.keep, ?_, ?_, ?_⟩
  · simp only [List.map_append, first.pcs, second.pcs]
  · intro event member
    rcases List.mem_append.mp member with h | h
    · exact first.sites _ h
    · exact second.sites _ h
  · intro event member addr width read
    rcases List.mem_append.mp member with h | h
    · exact first.readable _ h _ _ read
    · exact (congrArg State.mem first.keep) ▸ second.readable _ h _ _ read

theorem StepAt.segment {base stop : Addr} {i : Fin 53} {a b : State} (step : StepAt base stop i a b) :
    Segment base stop a b [observe a instructions[i.val]!] [i.val] := by
  refine ⟨step.trace, step.kept, ?_, ?_, ?_⟩
  · exact congrArg List.singleton step.pc
  · intro event member
    rcases List.mem_singleton.mp member with rfl
    exact ⟨i, step.pc, rfl⟩
  · intro event member
    rcases List.mem_singleton.mp member with rfl
    exact step.readable

def branch32 (s : State) (r : Reg) (immediate : BitVec 12) (delta : Addr) (taken : Bool) : State :=
  let t := compared32 s r (immediate.zeroExtend 32)
  if taken then t.setPC (t.pc + delta) else t.advancePC

theorem branchStep32 {base stop : Addr} {s : State} (i j : Fin 53) (live : Live base stop s)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) (seq : j.val = i.val + 1)
    (r : Reg) (imm : BitVec 12) (delta : Addr) (onEq : Bool)
    (cmp : instructions[i.val]! = .addSubImm .W32 .SUBS .xzr r imm false)
    (branch : instructions[j.val]! = .bCond (if onEq then .EQ else .NE) delta)
    (taken : Bool) (decision : ((s.readReg32 r == imm.zeroExtend 32) == onEq) = taken) :
    let mid := compared32 s r (imm.zeroExtend 32)
    let next := branch32 s r imm delta taken
    Segment base stop s next [observe s instructions[i.val]!, observe mid instructions[j.val]!] [i.val, j.val] := by
  have flag : ConditionHolds (if onEq then .EQ else .NE) (compared32 s r (imm.zeroExtend 32)).pstate = taken := by
    cases onEq <;> simp [ConditionHolds, compared32, State.setPState, State.advancePC, cmp32_eq] at decision ⊢
    · exact decision
    · exact decision
  let mid := compared32 s r (imm.zeroExtend 32)
  let next := branch32 s r imm delta taken
  have compared : StepAt base stop i s mid :=
    stepAt i live pc (neutral (by rw [cmp]; rfl)) (by rw [cmp, cmp32_effect])
  have nextPC : mid.pc = base + BitVec.ofNat 64 (4 * j.val) := by
    change s.pc + 4#64 = _
    rw [pc, seq, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have jump : StepAt base stop j mid next :=
    stepAt j (live.keep compared.kept) nextPC (neutral (by rw [branch]; rfl)) (by
      rw [branch]
      change (if ConditionHolds (if onEq then .EQ else .NE) mid.pstate then
        mid.setPC (mid.pc + delta) else mid.advancePC) = next
      have outcome : ConditionHolds (if onEq then .EQ else .NE) mid.pstate = taken := flag
      rw [outcome]
      rfl)
  exact compared.segment.trans jump.segment

private theorem finish_return {base stop : Addr} {s : State} (isLan : Bool)
    (live : Live base stop s) (atPC : s.pc = base + (if isLan then 204 else 196))
    (link : s.readReg64 .lr = stop) :
    ∃ t trace, Segment base stop s t trace (if isLan then [51, 52] else [49, 50]) ∧ t.pc = stop ∧
      t.readReg64 .x0 = (if isLan then 1 else 0) ∧ trace.length = 2 ∧ TraceReads trace [] := by
  let i : Fin 53 := if isLan then 51 else 49
  let j : Fin 53 := if isLan then 52 else 50
  let result : Addr := if isLan then 1 else 0
  let mid := (s.writeReg64 .x0 result).advancePC
  let final := mid.setPC stop
  have pc : s.pc = base + BitVec.ofNat 64 (4 * i.val) := by
    cases isLan <;> exact atPC
  have setRes : (program base).evalInst instructions[i.val]! s = mid := by
    cases isLan <;> rfl
  have first : StepAt base stop i s mid :=
    stepAt i live pc (neutral (by cases isLan <;> rfl)) setRes
  have nextPC : mid.pc = base + BitVec.ofNat 64 (4 * j.val) := by
    change s.pc + 4#64 = _
    rw [atPC, BitVec.add_assoc]
    cases isLan <;> rfl
  have second : StepAt base stop j mid final :=
    stepAt j (live.keep first.kept) nextPC (neutral (by cases isLan <;> rfl)) (by
      have retInstr : instructions[j.val]! = .ret .lr := by cases isLan <;> rfl
      rw [retInstr]
      change mid.setPC (mid.readReg64 .lr) = final
      rw [kept_link first.kept, link])
  have positions : [i.val, j.val] = (if isLan then [51, 52] else [49, 50]) := by cases isLan <;> rfl
  have joined := first.segment.trans second.segment
  change Segment base stop s final ([observe s instructions[i.val]!] ++ [observe mid instructions[j.val]!]) [i.val, j.val] at joined
  rw [positions] at joined
  refine ⟨final, _, joined, rfl, rfl, rfl, ?_⟩
  cases isLan <;> register_reads

def TailResult (base stop : Addr) (s : State) (lan : Bool) (budget : Nat)
    (slots : List Nat) (loans : List (Addr × Nat) := []) (readOrder : List (Addr × Nat) := []) : Prop :=
  ∃ t trace, Segment base stop s t trace slots ∧ t.pc = stop ∧
    t.readReg64 .x0 = (if lan then 1 else 0) ∧ trace.length ≤ budget ∧
    TraceReads trace loans ∧ trace.filterMap Observation.read = readOrder

private theorem TailResult.prefix {base stop : Addr} {s m : State} {head : List Observation}
    {lan : Bool} {budget : Nat} {loans readOrder : List (Addr × Nat)} {headSlots tailSlots : List Nat}
    (steps : Segment base stop s m head headSlots) (tail : TailResult base stop m lan budget tailSlots loans readOrder)
    (reads : TraceReads head loans := by register_reads) :
    TailResult base stop s lan (head.length + budget) (headSlots ++ tailSlots) loans
      (head.filterMap Observation.read ++ readOrder) := by
  obtain ⟨t, trace, segment, returned, result, bound, loaned, ordered⟩ := tail
  refine ⟨t, head ++ trace, steps.trans segment, returned, result, by simp [bound], ?_, ?_⟩
  · intro event member addr width read
    rcases List.mem_append.mp member with h | h
    · exact reads _ h _ _ read
    · exact loaned _ h _ _ read
  · rw [List.filterMap_append, ordered]

private theorem TailResult.weaken {base stop : Addr} {s : State} {lan : Bool} {budget limit : Nat}
    {loans readOrder : List (Addr × Nat)} {slots : List Nat}
    (tail : TailResult base stop s lan budget slots loans readOrder) (bound : budget ≤ limit) :
    TailResult base stop s lan limit slots loans readOrder := by
  obtain ⟨t, trace, segment, returned, result, small, reads, ordered⟩ := tail
  exact ⟨t, trace, segment, returned, result, Nat.le_trans small bound, reads, ordered⟩

private theorem TailResult.widen {base stop : Addr} {s : State} {lan : Bool} {budget : Nat}
    {small large readOrder : List (Addr × Nat)} {slots : List Nat}
    (tail : TailResult base stop s lan budget slots small readOrder)
    (all : ∀ range ∈ small, range ∈ large) : TailResult base stop s lan budget slots large readOrder := by
  obtain ⟨t, trace, segment, returned, result, bound, reads, ordered⟩ := tail
  exact ⟨t, trace, segment, returned, result, bound, fun e h a w eq => all _ (reads e h a w eq), ordered⟩

private theorem trace_no_reads {trace : List Observation} (none : TraceReads trace []) :
    trace.filterMap Observation.read = [] := by
  induction trace with
  | nil => rfl
  | cons e rest ih =>
    cases h : e.read with
    | none =>
      rw [List.filterMap_cons, h]
      exact ih (fun x p => none x (List.mem_cons_of_mem _ p))
    | some access => exact False.elim (List.not_mem_nil (none _ List.mem_cons_self _ _ h))

private theorem finish {base stop : Addr} {s : State} (lan : Bool)
    (live : Live base stop s) (atPC : s.pc = base + (if lan then 204 else 196))
    (link : s.readReg64 .lr = stop) : TailResult base stop s lan 2 (if lan then [51, 52] else [49, 50]) := by
  obtain ⟨t, trace, path, returned, result, length, reads⟩ := finish_return lan live atPC link
  exact ⟨t, trace, path, returned, result, Nat.le_of_eq length, reads, trace_no_reads reads⟩

private theorem jump_finish {base stop : Addr} {s : State} (i : Fin 53) (distance : Addr)
    (live : Live base stop s) (atPC : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (instr : instructions[i.val]! = .b distance) (target : BitVec.ofNat 64 (4 * i.val) + distance = 196#64)
    (link : s.readReg64 .lr = stop) : TailResult base stop s false 3 [i.val, 49, 50] := by
  let next := s.setPC (s.pc + distance)
  have jump : StepAt base stop i s next :=
    stepAt i live atPC (neutral (by rw [instr]; rfl)) (by rw [instr]; rfl)
  have landed : next.pc = base + 196#64 := by
    change s.pc + distance = _
    rw [atPC, BitVec.add_assoc, target]
  have neutral : (observe s instructions[i.val]!).read = none := by rw [instr]; rfl
  have done := (finish false (live.keep jump.kept) landed ((kept_link jump.kept).trans link)).prefix
    jump.segment (trace_cons_none neutral (trace_nil _))
  simpa only [List.filterMap_cons, List.filterMap_nil, neutral, List.nil_append] using done

private theorem branch32_pc (s : State) (r : Reg) (imm : BitVec 12)
    (distance : Addr) (taken : Bool) :
    (branch32 s r imm distance taken).pc =
      s.pc + 4#64 + (if taken then distance else 4#64) := by
  cases taken <;> rfl

private theorem branch32_reg (s : State) (r q : Reg) (imm : BitVec 12)
    (distance : Addr) (taken : Bool) :
    (branch32 s r imm distance taken).readReg32 q = s.readReg32 q := by
  cases taken <;> rfl

private theorem word_eq_octet (x : BitVec 8) (lit : BitVec 8) :
    x.zeroExtend 32 = lit.zeroExtend 32 ↔ x = lit := by
  constructor
  · intro same
    have shrunk := congrArg (fun v : BitVec 32 => v.setWidth 8) same
    simpa [BitVec.zeroExtend, BitVec.setWidth_setWidth] using shrunk
  · intro same
    rw [same]

private theorem word_beq_octet (x lit : BitVec 8) :
    (x.zeroExtend 32 == lit.zeroExtend 32) = (x == lit) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, word_eq_octet]

private theorem v4_test169 {base stop : Addr} {s : State} (a b : BitVec 8)
    (live : Live base stop s) (atPC : s.pc = base + 180#64)
    (first : s.readReg32 .x5 = a.zeroExtend 32) (second : s.readReg32 .x6 = b.zeroExtend 32)
    (link : s.readReg64 .lr = stop) :
    TailResult base stop s (if a = 169#8 then b == 254#8 else false) 6 (v4Test169 a b).slots := by
  by_cases is169 : a = 169#8
  · have test := branchStep32 (s := s) 45 46 live atPC rfl .x5 169 12 false rfl rfl false
      (by rw [first]; simp [is169])
    let next := branch32 s .x5 169 12 false
    have ready : Live base stop next := live.keep test.keep
    have pcNext : next.pc = base + 188#64 := by
      rw [branch32_pc, atPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have bNext : next.readReg32 .x6 = b.zeroExtend 32 := (branch32_reg ..).trans second
    let lan := b == 254#8
    have testLast := branchStep32 47 48 ready pcNext rfl .x6 254 12 true rfl rfl lan (by
      rw [bNext]
      change ((b.zeroExtend 32 == (254#8).zeroExtend 32) == true) = (b == 254#8)
      rw [word_beq_octet]
      simp)
    let final := branch32 next .x6 254 12 lan
    have pcFinal : final.pc = base + (if lan then 204 else 196) := by
      rw [branch32_pc, pcNext]
      cases lan <;> rw [BitVec.add_assoc, BitVec.add_assoc] <;> rfl
    have returned := finish lan (ready.keep testLast.keep) pcFinal
      ((kept_link testLast.keep).trans ((kept_link test.keep).trans link))
    simpa only [if_pos is169, v4Test169, planResult, Plan.prepend] using ((returned.prefix testLast).prefix test)
  · have test := branchStep32 (s := s) 45 46 live atPC rfl .x5 169 12 false rfl rfl true (by
      rw [first]
      change ((a.zeroExtend 32 == (169#8).zeroExtend 32) == false) = true
      rw [word_beq_octet]
      simp [is169])
    let next := branch32 s .x5 169 12 true
    have pcNext : next.pc = base + 196#64 := by
      rw [branch32_pc, atPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have returned := finish false (live.keep test.keep) pcNext ((kept_link test.keep).trans link)
    simpa only [if_neg is169, v4Test169, planResult, Plan.prepend] using (returned.prefix test).weaken (by change 4 ≤ 6; decide)

private theorem returnIfOctet {base stop : Addr} {s : State}
    (i j : Fin 53) (r : Reg) (byte expected : BitVec 8) (delta : Addr) (budget : Nat)
    (live : Live base stop s) (atPC : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (seq : j.val = i.val + 1) (value : s.readReg32 r = byte.zeroExtend 32)
    (cmp : instructions[i.val]! = .addSubImm .W32 .SUBS .xzr r (expected.zeroExtend 12) false)
    (branch : instructions[j.val]! = .bCond .EQ delta)
    (yes : BitVec.ofNat 64 (4 * i.val) + 4#64 + delta = 204#64)
    (link : s.readReg64 .lr = stop)
    (failPath : List Nat)
    (no : ∀ q : State, Live base stop q → q.pc = base + BitVec.ofNat 64 (4 * (j.val + 1)) →
      q.readReg64 .lr = stop → TailResult base stop q false budget failPath)
    (abundant : 2 ≤ budget) :
    TailResult base stop s (byte == expected) (2 + budget)
      ([i.val, j.val] ++ if byte == expected then [51, 52] else failPath) := by
  let success := byte == expected
  have step := branchStep32 i j live atPC seq r (expected.zeroExtend 12) delta true cmp branch success (by
    rw [value]
    have extend : (expected.zeroExtend 12).zeroExtend 32 = expected.zeroExtend 32 := by
      simp [BitVec.zeroExtend]
    rw [extend, word_beq_octet]
    simp [success])
  let next := branch32 s r (expected.zeroExtend 12) delta success
  have ready := live.keep step.keep
  have nextLink := (kept_link step.keep).trans link
  cases outcome : success
  · have landed : next.pc = base + BitVec.ofNat 64 (4 * (j.val + 1)) := by
      rw [branch32_pc, atPC, outcome, seq]
      change base + BitVec.ofNat 64 (4 * i.val) + 4#64 + 4#64 = _
      simp only [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    have tail := no next ready landed nextLink
    have returned := tail.prefix step (trace_cons_none (by rw [cmp]; rfl) (trace_cons_none (by rw [branch]; rfl) (trace_nil _)))
    have empty : ([observe s instructions[i.val]!, observe (compared32 s r ((expected.zeroExtend 12).zeroExtend 32))
          instructions[j.val]!]).filterMap Observation.read = [] :=
      trace_no_reads (trace_cons_none (by rw [cmp]; rfl)
        (trace_cons_none (by rw [branch]; rfl) (trace_nil _)))
    change TailResult base stop s success (2 + budget) ([i.val, j.val] ++ if success then [51, 52] else failPath)
    rw [outcome]
    simpa only [empty, List.nil_append] using returned
  · have landed : next.pc = base + 204#64 := by
      rw [branch32_pc, atPC, outcome]
      change base + BitVec.ofNat 64 (4 * i.val) + 4#64 + delta = _
      simpa only [← BitVec.add_assoc] using congrArg (fun off => base + off) yes
    have tail := (finish true ready landed nextLink).weaken abundant
    have returned := tail.prefix step (trace_cons_none (by rw [cmp]; rfl) (trace_cons_none (by rw [branch]; rfl) (trace_nil _)))
    have empty : ([observe s instructions[i.val]!, observe (compared32 s r ((expected.zeroExtend 12).zeroExtend 32))
          instructions[j.val]!]).filterMap Observation.read = [] :=
      trace_no_reads (trace_cons_none (by rw [cmp]; rfl)
        (trace_cons_none (by rw [branch]; rfl) (trace_nil _)))
    change TailResult base stop s success (2 + budget) ([i.val, j.val] ++ if success then [51, 52] else failPath)
    rw [outcome]
    simpa only [empty, List.nil_append] using returned

private theorem v4_test192 {base stop : Addr} {s : State} (a b : BitVec 8)
    (live : Live base stop s) (atPC : s.pc = base + 160#64)
    (first : s.readReg32 .x5 = a.zeroExtend 32) (second : s.readReg32 .x6 = b.zeroExtend 32)
    (link : s.readReg64 .lr = stop) :
    TailResult base stop s (if a = 192#8 then b == 168#8 else if a = 169#8 then b == 254#8 else false) 8 (v4Test192 a b).slots := by
  by_cases is192 : a = 192#8
  · have test := branchStep32 (s := s) 40 41 live atPC rfl .x5 192 16 false rfl rfl false
      (by rw [first]; simp [is192])
    let next := branch32 s .x5 192 16 false
    have ready : Live base stop next := live.keep test.keep
    have pcNext : next.pc = base + 168#64 := by
      rw [branch32_pc, atPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have nextByte : next.readReg32 .x6 = b.zeroExtend 32 := (branch32_reg ..).trans second
    have result := returnIfOctet 42 43 .x6 b 168 32 3 ready pcNext rfl nextByte rfl rfl rfl
      ((kept_link test.keep).trans link) [44, 49, 50] (fun q named pc ret =>
        jump_finish 44 20 named pc rfl rfl ret) (by decide)
    by_cases onSecond : b = 168#8 <;>
      simpa [is192, onSecond, v4Test192, planResult] using (result.prefix test).weaken (by change 7 ≤ 8; decide)
  · have test := branchStep32 (s := s) 40 41 live atPC rfl .x5 192 16 false rfl rfl true (by
      rw [first]
      change ((a.zeroExtend 32 == (192#8).zeroExtend 32) == false) = true
      rw [word_beq_octet]
      simp [is192])
    let next := branch32 s .x5 192 16 true
    have pcNext : next.pc = base + 180#64 := by
      rw [branch32_pc, atPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have result := v4_test169 a b (live.keep test.keep) pcNext
      ((branch32_reg ..).trans first) ((branch32_reg ..).trans second) ((kept_link test.keep).trans link)
    simpa only [if_neg is192, v4Test192, planResult, Plan.prepend] using result.prefix test

def masked32 (s : State) (dst src : Reg) (mask : Addr) : State :=
  (s.writeReg32 dst (s.readReg32 src &&& mask.truncate 32)).advancePC

private theorem mask_effect (base : Addr) (s : State) (dst src : Reg) (mask : Addr) :
    (program base).evalInst (.logicalImm .W32 .AND dst src mask) s = masked32 s dst src mask := by
  simp [Program.evalInst, execInstWithSvc, evalLogical, State.readReg, State.writeReg,
    State.writeReg32, masked32]

private theorem masked_value (s : State) (dst : BitVec 5) (src : Reg) (mask : BitVec 8) (byte : BitVec 8)
    (dstReg : dst ≠ 31#5) (data : s.readReg32 src = byte.zeroExtend 32)
    (maskWord : Addr) (lm : maskWord.truncate 32 = mask.zeroExtend 32) :
    (masked32 s (.gpr dst) src maskWord).readReg32 (.gpr dst) = (byte &&& mask).zeroExtend 32 := by
  have ordinary : (dst == 31#5) = false := by simpa using dstReg
  simp [masked32, State.advancePC, State.readReg32, State.readReg64, State.writeReg32, State.writeReg64,
    RegFile.read, RegFile.write, ordinary] at data ⊢
  change maskWord.setWidth 32 = mask.setWidth 32 at lm
  rw [data, lm]

private theorem v4_test172 {base stop : Addr} {s : State} (a b : BitVec 8)
    (live : Live base stop s) (atPC : s.pc = base + 136#64)
    (first : s.readReg32 .x5 = a.zeroExtend 32) (second : s.readReg32 .x6 = b.zeroExtend 32)
    (link : s.readReg64 .lr = stop) :
    TailResult base stop s
      (if a = 172#8 then b &&& 0xf0#8 == 0x10#8
       else if a = 192#8 then b == 168#8 else if a = 169#8 then b == 254#8 else false) 10 (v4Test172 a b).slots := by
  by_cases is172 : a = 172#8
  · have test := branchStep32 (s := s) 34 35 live atPC rfl .x5 172 20 false rfl rfl false
      (by rw [first]; simp [is172])
    let next := branch32 s .x5 172 20 false
    have ready : Live base stop next := live.keep test.keep
    have pcNext : next.pc = base + 144#64 := by
      rw [branch32_pc, atPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    let mask := 0x000000f0000000f0#64
    let filtered := masked32 next .x9 .x6 mask
    have adjust : StepAt base stop 36 next filtered := stepAt 36 ready pcNext (neutral rfl)
      (mask_effect base next .x9 .x6 mask)
    have pcFiltered : filtered.pc = base + 148#64 := by
      change next.pc + 4#64 = _
      rw [pcNext, BitVec.add_assoc]
      rfl
    have rawByte : next.readReg32 .x6 = b.zeroExtend 32 := (branch32_reg ..).trans second
    have filteredByte : filtered.readReg32 .x9 = (b &&& 0xf0#8).zeroExtend 32 :=
      masked_value next 9 .x6 0xf0 b (by decide) rawByte mask (by change (0x000000f0000000f0#64).truncate 32 = (0xf0#8).zeroExtend 32; decide +kernel)
    have final := returnIfOctet 37 38 .x9 (b &&& 0xf0#8) 0x10 52 3 (ready.keep adjust.kept)
      pcFiltered rfl filteredByte rfl rfl rfl ((kept_link adjust.kept).trans ((kept_link test.keep).trans link))
      [39, 49, 50] (fun q named pc ret => jump_finish 39 40 named pc rfl rfl ret) (by decide)
    by_cases onSecond : b &&& 0xf0#8 = 0x10#8 <;>
      simpa [is172, onSecond, v4Test172, planResult] using
        ((final.prefix adjust.segment).prefix test).weaken (by change 8 ≤ 10; decide)
  · have test := branchStep32 (s := s) 34 35 live atPC rfl .x5 172 20 false rfl rfl true (by
      rw [first]
      change ((a.zeroExtend 32 == (172#8).zeroExtend 32) == false) = true
      rw [word_beq_octet]
      simp [is172])
    let next := branch32 s .x5 172 20 true
    have pcNext : next.pc = base + 160#64 := by
      rw [branch32_pc, atPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have result := v4_test192 a b (live.keep test.keep) pcNext
      ((branch32_reg ..).trans first) ((branch32_reg ..).trans second) ((kept_link test.keep).trans link)
    simpa only [if_neg is172, v4Test172, planResult, Plan.prepend] using result.prefix test

private theorem v4_test10 {base stop : Addr} {s : State} (a b : BitVec 8)
    (live : Live base stop s) (atPC : s.pc = base + 128#64)
    (first : s.readReg32 .x5 = a.zeroExtend 32) (second : s.readReg32 .x6 = b.zeroExtend 32)
    (link : s.readReg64 .lr = stop) :
    TailResult base stop s
      (if a = 10#8 then true else if a = 172#8 then b &&& 0xf0#8 == 0x10#8
       else if a = 192#8 then b == 168#8 else if a = 169#8 then b == 254#8 else false) 12 (v4Test10 a b).slots := by
  by_cases is10 : a = 10#8
  · have test := branchStep32 (s := s) 32 33 live atPC rfl .x5 10 72 true rfl rfl true
      (by rw [first]; simp [is10])
    let next := branch32 s .x5 10 72 true
    have pcNext : next.pc = base + 204#64 := by
      rw [branch32_pc, atPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have returned := finish true (live.keep test.keep) pcNext ((kept_link test.keep).trans link)
    simpa only [if_pos is10, v4Test10, planResult, Plan.prepend] using (returned.prefix test).weaken (by change 4 ≤ 12; decide)
  · have test := branchStep32 (s := s) 32 33 live atPC rfl .x5 10 72 true rfl rfl false (by
      rw [first]
      change ((a.zeroExtend 32 == (10#8).zeroExtend 32) == true) = false
      rw [word_beq_octet]
      simp [is10])
    let next := branch32 s .x5 10 72 false
    have pcNext : next.pc = base + 136#64 := by
      rw [branch32_pc, atPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have result := v4_test172 a b (live.keep test.keep) pcNext
      ((branch32_reg ..).trans first) ((branch32_reg ..).trans second) ((kept_link test.keep).trans link)
    simpa only [if_neg is10, v4Test10, planResult, Plan.prepend] using result.prefix test

private theorem v4_test127 {base stop : Addr} {s : State} (a b : BitVec 8)
    (live : Live base stop s) (atPC : s.pc = base + 120#64)
    (first : s.readReg32 .x5 = a.zeroExtend 32) (second : s.readReg32 .x6 = b.zeroExtend 32)
    (link : s.readReg64 .lr = stop) : TailResult base stop s (ipv4Branches a b) 14 (v4Test127 a b).slots := by
  by_cases is127 : a = 127#8
  · have test := branchStep32 (s := s) 30 31 live atPC rfl .x5 127 80 true rfl rfl true
      (by rw [first]; simp [is127])
    let next := branch32 s .x5 127 80 true
    have pcNext : next.pc = base + 204#64 := by
      rw [branch32_pc, atPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have returned := finish true (live.keep test.keep) pcNext ((kept_link test.keep).trans link)
    simpa only [ipv4Branches, if_pos is127, v4Test127, planResult, Plan.prepend] using (returned.prefix test).weaken (by change 4 ≤ 14; decide)
  · have test := branchStep32 (s := s) 30 31 live atPC rfl .x5 127 80 true rfl rfl false (by
      rw [first]
      change ((a.zeroExtend 32 == (127#8).zeroExtend 32) == true) = false
      rw [word_beq_octet]
      simp [is127])
    let next := branch32 s .x5 127 80 false
    have pcNext : next.pc = base + 128#64 := by
      rw [branch32_pc, atPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have result := v4_test10 a b (live.keep test.keep) pcNext
      ((branch32_reg ..).trans first) ((branch32_reg ..).trans second) ((kept_link test.keep).trans link)
    simpa only [ipv4Branches, if_neg is127, v4Test127, planResult, Plan.prepend] using result.prefix test

theorem v4_body {base stop : Addr} {s : State} (live : Live base stop s)
    (atPC : s.pc = base + 112#64)
    (grant0 : s.mem.canRead (s.readReg64 .x2) 1 = true)
    (grant1 : s.mem.canRead (s.readReg64 .x2 + 1) 1 = true) (link : s.readReg64 .lr = stop) :
    TailResult base stop s (ipv4Branches (s.mem.read8 (s.readReg64 .x2)) (s.mem.read8 (s.readReg64 .x2 + 1))) 16
      (v4Plan (s.mem.read8 (s.readReg64 .x2)) (s.mem.read8 (s.readReg64 .x2 + 1))).slots
      [(s.readReg64 .x2, 1), (s.readReg64 .x2 + 1#64, 1)]
      [(s.readReg64 .x2, 1), (s.readReg64 .x2 + 1#64, 1)] := by
  let first := s.mem.read8 (s.readReg64 .x2)
  let second := s.mem.read8 (s.readReg64 .x2 + 1)
  let mid := (s.writeReg64 .x5 (first.zeroExtend 64)).advancePC
  let done := (mid.writeReg64 .x6 (second.zeroExtend 64)).advancePC
  have readFirst : StepAt base stop 28 s mid :=
    stepAt 28 live atPC (load_readable_byte s 5 2 0 (by simpa using grant0)) (by
      have effect := ldr8_effect base s 5 2 0 (by simpa using grant0)
      have unchanged : s.readReg64 (.gpr 2) + (0 : Addr) = s.readReg64 .x2 := by simp
      rw [unchanged] at effect
      exact effect)
  have midPC : mid.pc = base + 116#64 := by
    change s.pc + 4#64 = _
    rw [atPC, BitVec.add_assoc]
    rfl
  have midGrant : mid.mem.canRead (mid.readReg64 .x2 + 1) 1 = true := grant1
  have readSecond : StepAt base stop 29 mid done :=
    stepAt 29 (live.keep readFirst.kept) midPC (load_readable_byte mid 6 2 1 midGrant)
      (ldr8_effect base mid 6 2 1 midGrant)
  have finalPC : done.pc = base + 120#64 := by
    change mid.pc + 4#64 = _
    rw [midPC, BitVec.add_assoc]
    rfl
  have firstByte : done.readReg32 .x5 = first.zeroExtend 32 := by
    change (first.zeroExtend 64).truncate 32 = _
    simp [BitVec.zeroExtend]
  have secondByte : done.readReg32 .x6 = second.zeroExtend 32 := by
    change (second.zeroExtend 64).truncate 32 = _
    simp [BitVec.zeroExtend]
  have reads := readFirst.segment.trans readSecond.segment
  have tail := v4_test127 first second (live.keep reads.keep) finalPC firstByte secondByte
    ((kept_link reads.keep).trans link)
  have readWindow : TraceReads
      ([observe s instructions[28]!] ++ [observe mid instructions[29]!])
      [(s.readReg64 .x2, 1), (s.readReg64 .x2 + 1#64, 1)] := by
    intro event member a w touch
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with rfl | rfl
    · have pair : some (s.readReg64 .x2 + 0, 1) = some (a, w) := touch
      cases pair
      simp
    · have pair : some (s.readReg64 .x2 + 1#64, 1) = some (a, w) := touch
      cases pair
      simp
  have joined := (tail.widen (by simp)).prefix reads readWindow
  have order : ([observe s instructions[28]!] ++ [observe mid instructions[29]!]).filterMap Observation.read =
      [(s.readReg64 .x2, 1), (s.readReg64 .x2 + 1#64, 1)] := by
    change [(s.readReg64 .x2 + 0, 1), (s.readReg64 .x2 + 1#64, 1)] = _
    simp
  exact order ▸ joined

private theorem v6_link_local {base stop : Addr} {s : State}
    (live : Live base stop s) (atPC : s.pc = base + 92#64)
    (grant : s.mem.canRead (s.readReg64 .x2 + 1) 1 = true) (link : s.readReg64 .lr = stop) :
    TailResult base stop s (s.mem.read8 (s.readReg64 .x2 + 1) &&& 0xc0#8 == 0x80#8) 7
      (v6LinkLocal (s.mem.read8 (s.readReg64 .x2 + 1))).slots
      [(s.readReg64 .x2 + 1#64, 1)] [(s.readReg64 .x2 + 1#64, 1)] := by
  let octet := s.mem.read8 (s.readReg64 .x2 + 1)
  let mid := (s.writeReg64 .x6 (octet.zeroExtend 64)).advancePC
  have readSecond : StepAt base stop 23 s mid :=
    stepAt 23 live atPC (load_readable_byte s 6 2 1 grant) (ldr8_effect base s 6 2 1 grant)
  have midPC : mid.pc = base + 96#64 := by
    change s.pc + 4#64 = _
    rw [atPC, BitVec.add_assoc]
    rfl
  let mask := 0x000000c0000000c0#64
  let filtered := masked32 mid .x6 .x6 mask
  have adjust : StepAt base stop 24 mid filtered := stepAt 24 (live.keep readSecond.kept) midPC (neutral rfl)
    (mask_effect base mid .x6 .x6 mask)
  have pcFiltered : filtered.pc = base + 100#64 := by
    change mid.pc + 4#64 = _
    rw [midPC, BitVec.add_assoc]
    rfl
  have rawByte : mid.readReg32 .x6 = octet.zeroExtend 32 := by
    change (octet.zeroExtend 64).truncate 32 = _
    simp [BitVec.zeroExtend]
  have filteredByte : filtered.readReg32 .x6 = (octet &&& 0xc0#8).zeroExtend 32 :=
    masked_value mid 6 .x6 0xc0 octet (by decide) rawByte mask (by
      change (0x000000c0000000c0#64).truncate 32 = (0xc0#8).zeroExtend 32
      decide +kernel)
  have before := readSecond.segment.trans adjust.segment
  have result := returnIfOctet 25 26 .x6 (octet &&& 0xc0#8) 0x80 100 3 (live.keep before.keep)
    pcFiltered rfl filteredByte rfl rfl rfl ((kept_link before.keep).trans link)
    [27, 49, 50] (fun q named pc ret => jump_finish 27 88 named pc rfl rfl ret) (by decide)
  by_cases tested : octet &&& 0xc0#8 = 0x80#8
  all_goals
    have obtained := (result.widen (large := [(s.readReg64 .x2 + 1#64, 1)]) (by simp)).prefix before (by
      intro event member a w touch
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with rfl | rfl
      · have pair : some (s.readReg64 .x2 + 1#64, 1) = some (a, w) := touch
        cases pair
        exact List.mem_cons_self
      · contradiction)
    change TailResult base stop s (octet &&& 0xc0#8 == 0x80#8) 7
      (v6LinkLocal octet).slots [(s.readReg64 .x2 + 1#64, 1)] [(s.readReg64 .x2 + 1#64, 1)]
    simpa [v6LinkLocal, planResult, tested] using obtained

private theorem v6_test_fe {base stop : Addr} {s : State} {first32 : BitVec 8}
    (live : Live base stop s) (atPC : s.pc = base + 84#64)
    (first : s.readReg32 .x5 = first32.zeroExtend 32)
    (grant : s.mem.canRead (s.readReg64 .x2 + 1) 1 = true) (link : s.readReg64 .lr = stop) :
    TailResult base stop s (if first32 = 254#8 then
      s.mem.read8 (s.readReg64 .x2 + 1) &&& 0xc0#8 == 0x80#8 else false) 9
      (v6TestFe first32 (s.mem.read8 (s.readReg64 .x2 + 1))).slots
      [(s.readReg64 .x2 + 1#64, 1)] (v6LinkLocalReads (s.readReg64 .x2) first32) := by
  by_cases fe : first32 = 254#8
  · have test := branchStep32 (s := s) 21 22 live atPC rfl .x5 254 108 false rfl rfl false
      (by rw [first]; simp [fe])
    let next := branch32 s .x5 254 108 false
    have pcNext : next.pc = base + 92#64 := by
      rw [branch32_pc, atPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have nextGrant : next.mem.canRead (next.readReg64 .x2 + 1) 1 = true := grant
    have result := v6_link_local (live.keep test.keep) pcNext nextGrant ((kept_link test.keep).trans link)
    simpa only [if_pos fe, v6TestFe, v6LinkLocalReads, Plan.prepend] using result.prefix test
  · have test := branchStep32 (s := s) 21 22 live atPC rfl .x5 254 108 false rfl rfl true (by
      rw [first]
      change ((first32.zeroExtend 32 == (254#8).zeroExtend 32) == false) = true
      rw [word_beq_octet]
      simp [fe])
    let next := branch32 s .x5 254 108 true
    have pcNext : next.pc = base + 196#64 := by
      rw [branch32_pc, atPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have result := finish false (live.keep test.keep) pcNext ((kept_link test.keep).trans link)
    simpa only [if_neg fe, v6TestFe, v6LinkLocalReads, planResult] using ((result.widen (by simp)).prefix test).weaken (by change 4 ≤ 9; decide)

theorem v6_nonzero_body {base stop : Addr} {s : State}
    (live : Live base stop s) (atPC : s.pc = base + 68#64)
    (grant0 : s.mem.canRead (s.readReg64 .x2) 1 = true)
    (grant1 : s.mem.canRead (s.readReg64 .x2 + 1) 1 = true) (link : s.readReg64 .lr = stop) :
    let octet := s.mem.read8 (s.readReg64 .x2)
    TailResult base stop s (if octet &&& 0xfe#8 = 0xfc#8 then true else
      if octet = 254#8 then s.mem.read8 (s.readReg64 .x2 + 1) &&& 0xc0#8 == 0x80#8 else false) 13
      (v6Nonzero octet (s.mem.read8 (s.readReg64 .x2 + 1))).slots
      [(s.readReg64 .x2, 1), (s.readReg64 .x2 + 1#64, 1)] (v6NonzeroReads (s.readReg64 .x2) octet) := by
  let octet := s.mem.read8 (s.readReg64 .x2)
  let mid := (s.writeReg64 .x5 (octet.zeroExtend 64)).advancePC
  have readFirst : StepAt base stop 17 s mid :=
    stepAt 17 live atPC (load_readable_byte s 5 2 0 (by simpa using grant0)) (by
      have effect := ldr8_effect base s 5 2 0 (by simpa using grant0)
      have unchanged : s.readReg64 (.gpr 2) + (0 : Addr) = s.readReg64 .x2 := by simp
      rw [unchanged] at effect
      exact effect)
  have midPC : mid.pc = base + 72#64 := by
    change s.pc + 4#64 = _
    rw [atPC, BitVec.add_assoc]
    rfl
  let mask := 0x000000fe000000fe#64
  let filtered := masked32 mid .x6 .x5 mask
  have adjust : StepAt base stop 18 mid filtered := stepAt 18 (live.keep readFirst.kept) midPC (neutral rfl)
    (mask_effect base mid .x6 .x5 mask)
  have pcFiltered : filtered.pc = base + 76#64 := by
    change mid.pc + 4#64 = _
    rw [midPC, BitVec.add_assoc]
    rfl
  have rawByte : mid.readReg32 .x5 = octet.zeroExtend 32 := by
    change (octet.zeroExtend 64).truncate 32 = _
    simp [BitVec.zeroExtend]
  have filteredByte : filtered.readReg32 .x6 = (octet &&& 0xfe#8).zeroExtend 32 :=
    masked_value mid 6 .x5 0xfe octet (by decide) rawByte mask (by
      change (0x000000fe000000fe#64).truncate 32 = (0xfe#8).zeroExtend 32
      decide +kernel)
  have before := readFirst.segment.trans adjust.segment
  have ready := live.keep before.keep
  have window : TraceReads ([observe s instructions[17]!] ++ [observe mid instructions[18]!])
      [(s.readReg64 .x2, 1), (s.readReg64 .x2 + 1#64, 1)] := by
    intro event member a w touch
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with rfl | rfl
    · have pair : some (s.readReg64 .x2 + 0, 1) = some (a, w) := touch
      cases pair
      simp
    · contradiction
  change TailResult base stop s (if octet &&& 0xfe#8 = 0xfc#8 then true else
    if octet = 254#8 then s.mem.read8 (s.readReg64 .x2 + 1) &&& 0xc0#8 == 0x80#8 else false) 13
    (v6Nonzero octet (s.mem.read8 (s.readReg64 .x2 + 1))).slots
    [(s.readReg64 .x2, 1), (s.readReg64 .x2 + 1#64, 1)] (v6NonzeroReads (s.readReg64 .x2) octet)
  by_cases ula : octet &&& 0xfe#8 = 0xfc#8
  · have test := branchStep32 19 20 ready pcFiltered rfl .x6 252 124 true rfl rfl true
      (by rw [filteredByte, ula]; rfl)
    let next := branch32 filtered .x6 252 124 true
    have landed : next.pc = base + 204#64 := by
      rw [branch32_pc, pcFiltered, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have result := finish true (ready.keep test.keep) landed ((kept_link test.keep).trans ((kept_link before.keep).trans link))
    have completed := (((result.widen (by simp)).prefix test).prefix before window).weaken (by change 6 ≤ 13; decide)
    change TailResult base stop s true 13 [17, 18, 19, 20, 51, 52]
      [(s.readReg64 .x2, 1), (s.readReg64 .x2 + 1#64, 1)] [(s.readReg64 .x2 + 0#64, 1)] at completed
    rw [BitVec.add_zero] at completed
    simpa only [if_pos ula, v6Nonzero, v6NonzeroReads, planResult] using completed
  · have test := branchStep32 19 20 ready pcFiltered rfl .x6 252 124 true rfl rfl false (by
      rw [filteredByte]
      change (((octet &&& 0xfe#8).zeroExtend 32 == (252#8).zeroExtend 32) == true) = false
      rw [word_beq_octet]
      simp [ula])
    let next := branch32 filtered .x6 252 124 false
    have landed : next.pc = base + 84#64 := by
      rw [branch32_pc, pcFiltered, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have nextFirst : next.readReg32 .x5 = octet.zeroExtend 32 := (branch32_reg ..).trans rawByte
    have nextGrant : next.mem.canRead (next.readReg64 .x2 + 1) 1 = true := grant1
    have result := v6_test_fe (ready.keep test.keep) landed nextFirst nextGrant
      ((kept_link test.keep).trans ((kept_link before.keep).trans link))
    have sameLoad : next.mem.read8 (next.readReg64 .x2 + 1) = s.mem.read8 (s.readReg64 .x2 + 1) := rfl
    change TailResult base stop next (if octet = 254#8 then
      next.mem.read8 (next.readReg64 .x2 + 1) &&& 0xc0#8 == 0x80#8 else false) 9
      (v6TestFe octet (next.mem.read8 (next.readReg64 .x2 + 1))).slots
      [(s.readReg64 .x2 + 1#64, 1)] (v6LinkLocalReads (s.readReg64 .x2) octet) at result
    rw [sameLoad] at result
    have wide := (result.widen (fun r h => List.mem_cons_of_mem (s.readReg64 .x2, 1) h)).prefix test
    have completed := wide.prefix before window
    change TailResult base stop s _
      13 ([17, 18, 19, 20] ++ (v6TestFe octet (s.mem.read8 (s.readReg64 .x2 + 1))).slots)
      [(s.readReg64 .x2, 1), (s.readReg64 .x2 + 1#64, 1)]
      ((s.readReg64 .x2 + 0#64, 1) :: v6LinkLocalReads (s.readReg64 .x2) octet) at completed
    rw [BitVec.add_zero] at completed
    simpa only [if_neg ula, v6Nonzero, v6NonzeroReads, Plan.prepend] using completed

def compared64 (s : State) (left right : Addr) : State :=
  (s.setPState (AddWithCarry64 left (~~~right) true).2).advancePC

def branch64 (s : State) (left right delta : Addr) (taken : Bool) : State :=
  let mid := compared64 s left right
  if taken then mid.setPC (mid.pc + delta) else mid.advancePC

private theorem branchStep64 {base stop : Addr} {s : State} (i j : Fin 53) (live : Live base stop s)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) (seq : j.val = i.val + 1)
    (left right delta : Addr) (onEq taken : Bool)
    (cmp : (program base).evalInst instructions[i.val]! s = compared64 s left right)
    (noRead : (observe s instructions[i.val]!).read = none)
    (branch : instructions[j.val]! = .bCond (if onEq then .EQ else .NE) delta)
    (decision : ((left == right) == onEq) = taken) :
    let mid := compared64 s left right
    let next := branch64 s left right delta taken
    Segment base stop s next [observe s instructions[i.val]!, observe mid instructions[j.val]!] [i.val, j.val] := by
  let mid := compared64 s left right
  let next := branch64 s left right delta taken
  have compare := stepAt i live pc (neutral noRead) cmp
  have nextPC : mid.pc = base + BitVec.ofNat 64 (4 * j.val) := by
    change s.pc + 4#64 = _
    rw [pc, seq, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have flag : ConditionHolds (if onEq then .EQ else .NE) mid.pstate = taken := by
    have z : mid.pstate.z = (left == right) := cmp64_eq _ _
    cases onEq <;> simp [ConditionHolds, z] at decision ⊢
    · exact decision
    · exact decision
  have second : StepAt base stop j mid next :=
    stepAt j (live.keep compare.kept) nextPC (neutral (by rw [branch]; rfl)) (by
      rw [branch]
      change (if ConditionHolds (if onEq then .EQ else .NE) mid.pstate then mid.setPC (mid.pc + delta)
        else mid.advancePC) = next
      rw [flag]
      rfl)
  exact compare.segment.trans second.segment

private theorem branch64_pc (s : State) (left right delta : Addr) (taken : Bool) :
    (branch64 s left right delta taken).pc = s.pc + 4#64 + (if taken then delta else 4#64) := by
  cases taken <;> rfl

private theorem add64_sum (a b : Addr) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a + b
  simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_add, BitVec.add_comm]

private theorem add64_effect (base : Addr) (s : State) (dst src : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD dst src imm false) s =
      (s.writeReg64 dst (s.readReg64 src + imm.zeroExtend 64)).advancePC := by
  change (s.writeReg64 dst (AddWithCarry64 (s.readReg64 src) (imm.zeroExtend 64) false).1).advancePC = _
  rw [add64_sum]

private theorem cmp64_immediate (base : Addr) (s : State) (src : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr src imm false) s =
      compared64 s (s.readReg64 src) (imm.zeroExtend 64) := rfl

private theorem cmp64_register (base : Addr) (s : State) (lhs rhs : Reg) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr lhs rhs .LSL 0) s =
      compared64 s (s.readReg64 lhs) (s.readReg64 rhs) := by
  change (s.setPState (AddWithCarry64 (s.readReg64 lhs) (~~~(s.readReg64 rhs <<< 0)) true).2).advancePC = _
  rw [BitVec.shiftLeft_zero]
  rfl

private theorem low32_mask (value : Addr) : value &&& 0xffffffff#64 = (value.extractLsb' 0 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  change value.toNat &&& (2 ^ 32 - 1) = (value.toNat % 2 ^ 32) % 2 ^ 64
  have within : value.toNat % 2 ^ 32 < 2 ^ 64 := by
    have h := Nat.mod_lt value.toNat (by decide : 0 < 2 ^ 32)
    omega
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt within]

private theorem memory_byte0 (m : Memory) (address : Addr) :
    (m.read64 address).extractLsb' 0 8 = m.read8 address := by
  simp only [Memory.read64, BitVec.extractLsb'_append_eq_ite]
  simp

private theorem memory_byte1 (m : Memory) (address : Addr) :
    (m.read64 address).extractLsb' 8 8 = m.read8 (address + 1#64) := by
  simp only [Memory.read64, BitVec.extractLsb'_append_eq_ite]
  simp

private theorem memory_byte4 (m : Memory) (address : Addr) :
    (m.read64 address).extractLsb' 32 8 = m.read8 (address + 4#64) := by
  simp only [Memory.read64, BitVec.extractLsb'_append_eq_ite]
  simp

private theorem memory_byte5 (m : Memory) (address : Addr) :
    (m.read64 address).extractLsb' 40 8 = m.read8 (address + 5#64) := by
  simp only [Memory.read64, BitVec.extractLsb'_append_eq_ite]
  simp

private theorem readable_slice {m : Memory} {p : Addr} {n skip width : Nat}
    (grant : m.canRead p n = true) (fits : skip + width ≤ n) :
    m.canRead (p + BitVec.ofNat 64 skip) width = true := by
  have split : n = skip + (width + (n - skip - width)) := by omega
  rw [split, Discv5.Copy.ARM64.canRead_split (p := skip)] at grant
  have suffix := (Bool.and_eq_true_iff.mp grant).2
  rw [Discv5.Copy.ARM64.canRead_split (p := width)] at suffix
  exact (Bool.and_eq_true_iff.mp suffix).1

private theorem mapped_body {base stop : Addr} {s : State} (hi : Addr)
    (live : Live base stop s) (atPC : s.pc = base + 44#64)
    (word : s.readReg64 .x4 = hi) (memory : hi = s.mem.read64 (s.readReg64 .x2 + 8))
    (grant0 : s.mem.canRead (s.readReg64 .x2 + 12) 1 = true)
    (grant1 : s.mem.canRead (s.readReg64 .x2 + 13) 1 = true) (link : s.readReg64 .lr = stop) :
    TailResult base stop s (if hi.extractLsb' 0 32 = 0xffff0000#32 then
      ipv4Branches (hi.extractLsb' 32 8) (hi.extractLsb' 40 8) else false) 22
      (v6Mapped hi).slots [(s.readReg64 .x2 + 12#64, 1), (s.readReg64 .x2 + 13#64, 1)]
      (v6MappedReads (s.readReg64 .x2) hi) := by
  let lower := (hi.extractLsb' 0 32).zeroExtend 64
  let lowMask := (s.writeReg64 .x5 lower).advancePC
  have masked : StepAt base stop 11 s lowMask :=
    stepAt 11 live atPC (neutral rfl) (by
      change (s.writeReg64 .x5 (s.readReg64 .x4 &&& 0xffffffff#64)).advancePC = _
      rw [word, low32_mask])
  let matchWord := (lowMask.writeReg64 .x6 0xffff0000#64).advancePC
  have maskPC : lowMask.pc = base + 48#64 := by
    change s.pc + 4#64 = _
    rw [atPC, BitVec.add_assoc]
    rfl
  have loaded : StepAt base stop 12 lowMask matchWord :=
    stepAt 12 (live.keep masked.kept) maskPC (neutral rfl) rfl
  have before := masked.segment.trans loaded.segment
  have comparePC : matchWord.pc = base + 52#64 := by
    change lowMask.pc + 4#64 = _
    rw [maskPC, BitVec.add_assoc]
    rfl
  have cmp : (program base).evalInst instructions[13]! matchWord = compared64 matchWord lower 0xffff0000#64 :=
    cmp64_register base matchWord .x5 .x6
  have matchLower : lower = 0xffff0000#64 ↔ hi.extractLsb' 0 32 = 0xffff0000#32 := by
    constructor
    · intro eq
      have low := congrArg (fun v : Addr => v.truncate 32) eq
      simpa [lower] using low
    · intro eq
      simp [lower, eq]
  by_cases mapped : hi.extractLsb' 0 32 = 0xffff0000#32
  · have check := branchStep64 13 14 (live.keep before.keep) comparePC rfl lower 0xffff0000#64 140
      false false cmp rfl rfl (by simp [matchLower.mpr mapped])
    let adjust := branch64 matchWord lower 0xffff0000#64 140 false
    have adjustPC : adjust.pc = base + 60#64 := by
      rw [branch64_pc, comparePC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    let ptr := (adjust.writeReg64 .x2 (s.readReg64 .x2 + 12)).advancePC
    have moved : StepAt base stop 15 adjust ptr :=
      stepAt 15 ((live.keep before.keep).keep check.keep) adjustPC (neutral rfl)
        (add64_effect base adjust .x2 .x2 12)
    have ptrPC : ptr.pc = base + 64#64 := by
      change adjust.pc + 4#64 = _
      rw [adjustPC, BitVec.add_assoc]
      rfl
    let tail := ptr.setPC (base + 112#64)
    have jump : StepAt base stop 16 ptr tail :=
      stepAt 16 (((live.keep before.keep).keep check.keep).keep moved.kept) ptrPC
        (neutral rfl) (by
          change ptr.setPC (ptr.pc + 48#64) = _
          rw [ptrPC, BitVec.add_assoc]
          rfl)
    have prep := before.trans (check.trans (moved.segment.trans jump.segment))
    have ready := live.keep prep.keep
    have grantTail0 : tail.mem.canRead (tail.readReg64 .x2) 1 = true := grant0
    have grantTail1 : tail.mem.canRead (tail.readReg64 .x2 + 1) 1 = true := by
      change s.mem.canRead ((s.readReg64 .x2 + 12#64) + 1#64) 1 = true
      simpa [BitVec.add_assoc] using grant1
    have inner := v4_body ready rfl grantTail0 grantTail1 ((kept_link prep.keep).trans link)
    have firstByte : tail.mem.read8 (tail.readReg64 .x2) = hi.extractLsb' 32 8 := by
      rw [memory, memory_byte4]
      change s.mem.read8 (s.readReg64 .x2 + 12#64) = s.mem.read8 (s.readReg64 .x2 + 8 + 4#64)
      rw [BitVec.add_assoc]
      rfl
    have secondByte : tail.mem.read8 (tail.readReg64 .x2 + 1) = hi.extractLsb' 40 8 := by
      rw [memory, memory_byte5]
      change s.mem.read8 (s.readReg64 .x2 + 12#64 + 1#64) = s.mem.read8 (s.readReg64 .x2 + 8 + 5#64)
      rw [BitVec.add_assoc, BitVec.add_assoc]
      rfl
    rw [firstByte, secondByte] at inner
    have ports : [(tail.readReg64 .x2, 1), (tail.readReg64 .x2 + 1#64, 1)] =
        [(s.readReg64 .x2 + 12#64, 1), (s.readReg64 .x2 + 13#64, 1)] := by
      change [(s.readReg64 .x2 + 12#64, 1), (s.readReg64 .x2 + 12#64 + 1#64, 1)] = _
      rw [BitVec.add_assoc]
      rfl
    rw [ports] at inner
    have actualOrder : v4Reads (s.readReg64 .x2 + 12#64) =
        [(s.readReg64 .x2 + 12#64, 1), (s.readReg64 .x2 + 13#64, 1)] := by
      simp [v4Reads, BitVec.add_assoc]
    simpa only [if_pos mapped, v6Mapped, v6MappedReads, Plan.prepend, actualOrder] using inner.prefix prep
  · have neq := mt matchLower.mp mapped
    have check := branchStep64 13 14 (live.keep before.keep) comparePC rfl lower 0xffff0000#64 140
      false true cmp rfl rfl (by simp [neq])
    let tail := branch64 matchWord lower 0xffff0000#64 140 true
    have tailPC : tail.pc = base + 196#64 := by
      rw [branch64_pc, comparePC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have prep := before.trans check
    have returned := finish false (live.keep prep.keep) tailPC ((kept_link prep.keep).trans link)
    simpa only [if_neg mapped, v6Mapped, v6MappedReads, planResult] using ((returned.widen (by simp)).prefix prep).weaken (by change 6 ≤ 22; decide)

private theorem v6_zero_body {base stop : Addr} {s : State} (hi : Addr)
    (live : Live base stop s) (atPC : s.pc = base + 28#64)
    (word : s.readReg64 .x4 = hi) (memory : hi = s.mem.read64 (s.readReg64 .x2 + 8))
    (grant0 : s.mem.canRead (s.readReg64 .x2 + 12) 1 = true)
    (grant1 : s.mem.canRead (s.readReg64 .x2 + 13) 1 = true) (link : s.readReg64 .lr = stop) :
    TailResult base stop s (if hi = 0x0100000000000000#64 then true
      else if hi.extractLsb' 0 32 = 0xffff0000#32 then
        ipv4Branches (hi.extractLsb' 32 8) (hi.extractLsb' 40 8) else false) 26
      (v6Zero hi).slots [(s.readReg64 .x2 + 12#64, 1), (s.readReg64 .x2 + 13#64, 1)]
      (v6ZeroReads (s.readReg64 .x2) hi) := by
  let literal := 0x0100000000000000#64
  let mid := (s.writeReg64 .x5 1).advancePC
  have mov : StepAt base stop 7 s mid := stepAt 7 live atPC (neutral rfl) rfl
  let shifted := (mid.writeReg64 .x5 literal).advancePC
  have midPC : mid.pc = base + 32#64 := by
    change s.pc + 4#64 = _
    rw [atPC, BitVec.add_assoc]
    rfl
  have shift : StepAt base stop 8 mid shifted :=
    stepAt 8 (live.keep mov.kept) midPC (neutral rfl) (by
      change (mid.writeReg64 .x5 (evalBitfield .W64 .UBFM (mid.readReg64 .x5) (mid.readReg64 .x5) 8 7)).advancePC = shifted
      have atOne : mid.readReg64 .x5 = 1#64 := rfl
      rw [atOne]
      have shiftedValue : evalBitfield .W64 .UBFM 1#64 1#64 8 7 = 0x0100000000000000#64 := by
        decide +kernel
      rw [shiftedValue])
  have shiftedPC : shifted.pc = base + 36#64 := by
    change mid.pc + 4#64 = _
    rw [midPC, BitVec.add_assoc]
    rfl
  have before := mov.segment.trans shift.segment
  have cmp : (program base).evalInst instructions[9]! shifted = compared64 shifted hi literal := by
    have h := cmp64_register base shifted .x4 .x5
    change (program base).evalInst instructions[9]! shifted =
      compared64 shifted (s.readReg64 .x4) literal at h
    rwa [word] at h
  by_cases loopback : hi = 0x0100000000000000#64
  · have check := branchStep64 9 10 (live.keep before.keep) shiftedPC rfl hi literal 164 true true
      cmp rfl rfl (by simp [literal, loopback])
    let next := branch64 shifted hi literal 164 true
    have nextPC : next.pc = base + 204#64 := by
      rw [branch64_pc, shiftedPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have prep := before.trans check
    have result := finish true (live.keep prep.keep) nextPC ((kept_link prep.keep).trans link)
    simpa only [if_pos loopback, v6Zero, v6ZeroReads, planResult] using ((result.widen (by simp)).prefix prep).weaken (by change 6 ≤ 26; decide)
  · have check := branchStep64 9 10 (live.keep before.keep) shiftedPC rfl hi literal 164 true false
      cmp rfl rfl (by simp [literal, loopback])
    let next := branch64 shifted hi literal 164 false
    have nextPC : next.pc = base + 44#64 := by
      rw [branch64_pc, shiftedPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have prep := before.trans check
    have result := mapped_body hi (live.keep prep.keep) nextPC word memory grant0 grant1
      ((kept_link prep.keep).trans link)
    simpa only [if_neg loopback, v6Zero, v6ZeroReads, Plan.prepend] using result.prefix prep

def v6Loans (p : Addr) : List (Addr × Nat) :=
  [(p, 8), (p + 8#64, 8), (p, 1), (p + 1#64, 1), (p + 12#64, 1), (p + 13#64, 1)]

def endpointLoans (p : Addr) : List (Addr × Nat) :=
  (p + 8#64, 8) :: v6Loans (p + 16#64)

private theorem v6_body {base stop : Addr} {s : State} (live : Live base stop s)
    (pc : s.pc = base + 16#64) (grant : s.mem.canRead (s.readReg64 .x2) 16 = true)
    (link : s.readReg64 .lr = stop) :
    let x := s.readReg64 .x2
    TailResult base stop s (classifyBranches 6#64 ⟨s.mem.read64 x, s.mem.read64 (x + 8)⟩) 29
      (v6Plan ⟨s.mem.read64 x, s.mem.read64 (x + 8)⟩).slots (v6Loans x)
      (v6Reads x ⟨s.mem.read64 x, s.mem.read64 (x + 8)⟩) := by
  let address := s.readReg64 .x2
  let lo := s.mem.read64 address
  let hi := s.mem.read64 (address + 8)
  have part0 : s.mem.canRead address 8 = true := by
    simpa using readable_slice (skip := 0) (width := 8) grant (by decide)
  let first := (s.writeReg64 .x3 lo).advancePC
  have readLow : StepAt base stop 4 s first :=
    stepAt 4 live pc (load_readable_word s 3 2 0 (by simpa using part0)) (by
      have effect := ldr64_effect base s 3 2 0 (by simpa using part0)
      have unchanged : s.readReg64 (.gpr 2) + (0 : Addr) = address := by simp [address]
      rw [unchanged] at effect
      exact effect)
  have firstPC : first.pc = base + 20#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have part1 : first.mem.canRead (first.readReg64 .x2 + 8) 8 = true :=
    readable_slice (skip := 8) (width := 8) grant (by decide)
  let second := (first.writeReg64 .x4 hi).advancePC
  have readHigh : StepAt base stop 5 first second :=
    stepAt 5 (live.keep readLow.kept) firstPC (load_readable_word first 4 2 8 part1)
      (ldr64_effect base first 4 2 8 part1)
  have secondPC : second.pc = base + 24#64 := by
    change first.pc + 4#64 = _
    rw [firstPC, BitVec.add_assoc]
    rfl
  have readBoth := readLow.segment.trans readHigh.segment
  have ready := live.keep readBoth.keep
  have reader : TraceReads
      (([observe s instructions[4]!] ++ [observe first instructions[5]!]) ++
        [observe second instructions[6]!]) (v6Loans address) := by
    intro event member a w touch
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with (rfl | rfl) | rfl
    · have pair : some (address + 0, 8) = some (a, w) := touch
      cases pair
      simp [v6Loans]
    · have pair : some (address + 8#64, 8) = some (a, w) := touch
      cases pair
      simp [v6Loans]
    · contradiction
  have initialReads : (([observe s instructions[4]!] ++ [observe first instructions[5]!]) ++ [observe second instructions[6]!]).filterMap Observation.read =
      [(address, 8), (address + 8#64, 8)] := by
    change [(address + 0, 8), (address + 8#64, 8)] = _
    simp
  change TailResult base stop s (classifyBranches 6#64 ⟨lo, hi⟩) 29
    (v6Plan ⟨lo, hi⟩).slots (v6Loans address) (v6Reads address ⟨lo, hi⟩)
  by_cases nonzero : lo ≠ 0#64
  · let third := second.setPC (base + 68#64)
    have jump : StepAt base stop 6 second third := stepAt 6 ready secondPC (neutral rfl) (by
      change (if ((lo == 0#64) != true) then second.setPC (second.pc + 44#64) else second.advancePC) = third
      have test : (lo == 0#64) = false := by simp [nonzero]
      rw [test, secondPC]
      simp [third, BitVec.add_assoc])
    have steps := readBoth.trans jump.segment
    have full0 : third.mem.canRead (third.readReg64 .x2) 1 = true := by
      simpa using readable_slice (skip := 0) (width := 1) grant (by decide)
    have full1 : third.mem.canRead (third.readReg64 .x2 + 1) 1 = true :=
      readable_slice (skip := 1) (width := 1) grant (by decide)
    have body := v6_nonzero_body (live.keep steps.keep) rfl full0 full1 ((kept_link steps.keep).trans link)
    have firstByte : (AddressBytes.mk lo hi).firstByte = third.mem.read8 (third.readReg64 .x2) :=
      memory_byte0 s.mem address
    have secondByte : (AddressBytes.mk lo hi).secondByte = third.mem.read8 (third.readReg64 .x2 + 1) :=
      memory_byte1 s.mem address
    have expanded : classifyBranches 6#64 ⟨lo, hi⟩ =
        (if third.mem.read8 (third.readReg64 .x2) &&& 0xfe#8 = 0xfc#8 then true
        else if third.mem.read8 (third.readReg64 .x2) = 254#8 then
          third.mem.read8 (third.readReg64 .x2 + 1) &&& 0xc0#8 == 0x80#8 else false) := by
      unfold classifyBranches
      rw [if_neg (by decide : 6#64 ≠ 4#64), if_pos (show (AddressBytes.mk lo hi).first ≠ 0#64 from nonzero),
        firstByte, secondByte]
    rw [expanded]
    have reads : ∀ r ∈ [(third.readReg64 .x2, 1), (third.readReg64 .x2 + 1#64, 1)], r ∈ v6Loans address := by
      change ∀ r ∈ [(address, 1), (address + 1#64, 1)], r ∈ v6Loans address
      simp only [List.mem_cons, List.not_mem_nil, or_false, v6Loans]
      intro r known
      rcases known with rfl | rfl <;> simp
    rw [v6Plan, v6Reads]
    simp only [if_pos (show (AddressBytes.mk lo hi).first ≠ 0#64 from nonzero), firstByte, secondByte, Plan.prepend]
    have completed := ((body.widen reads).prefix steps reader).weaken (by change 16 ≤ 29; decide)
    exact initialReads ▸ completed
  · let third := second.advancePC
    have jump : StepAt base stop 6 second third := stepAt 6 ready secondPC (neutral rfl) (by
      change (if ((lo == 0#64) != true) then second.setPC (second.pc + 44#64) else second.advancePC) = third
      have test : (lo == 0#64) = true := by simpa using Classical.byContradiction nonzero
      rw [test]
      rfl)
    have thirdPC : third.pc = base + 28#64 := by
      change second.pc + 4#64 = _
      rw [secondPC, BitVec.add_assoc]
      rfl
    have steps := readBoth.trans jump.segment
    have mapped0 : third.mem.canRead (third.readReg64 .x2 + 12) 1 = true :=
      readable_slice (skip := 12) (width := 1) grant (by decide)
    have mapped1 : third.mem.canRead (third.readReg64 .x2 + 13) 1 = true :=
      readable_slice (skip := 13) (width := 1) grant (by decide)
    have body := v6_zero_body hi (live.keep steps.keep) thirdPC rfl rfl mapped0 mapped1
      ((kept_link steps.keep).trans link)
    have completed := (body.widen (show ∀ r ∈ [(address + 12#64, 1), (address + 13#64, 1)],
        r ∈ v6Loans address from by
      simp only [List.mem_cons, List.not_mem_nil, or_false, v6Loans]
      intro r known
      rcases known with rfl | rfl <;> simp)).prefix steps reader
    rw [v6Plan, v6Reads]
    simp only [classifyBranches, if_neg (by decide : 6#64 ≠ 4#64),
      if_neg (show ¬(AddressBytes.mk lo hi).first ≠ 0#64 from nonzero), Plan.prepend,
      AddressBytes.mappedFirst, AddressBytes.mappedSecond]
    exact initialReads ▸ completed

theorem full_body {base stop : Addr} {s : State}
    (live : Live base stop s) (atEntry : s.pc = base)
    (metadataGrant : s.mem.canRead (s.readReg64 .x0 + 8) 24 = true)
    (link : s.readReg64 .lr = stop) :
    let endpoint := s.readReg64 .x0
    TailResult base stop s
      (classifyBranches (s.mem.read64 (endpoint + 8)) (addressBytes s.mem endpoint)) 33
      (plan (s.mem.read64 (endpoint + 8)) (addressBytes s.mem endpoint)).slots (endpointLoans endpoint)
      (publicReads endpoint (s.mem.read64 (endpoint + 8)) (addressBytes s.mem endpoint)) := by
  let endpoint := s.readReg64 .x0
  let family := s.mem.read64 (endpoint + 8)
  let first := (s.writeReg64 .x1 family).advancePC
  have headGrant : s.mem.canRead (endpoint + 8) 8 = true := by
    simpa using readable_slice (skip := 0) (width := 8) metadataGrant (by decide)
  have readFamily : StepAt base stop 0 s first :=
    stepAt 0 live (by simpa using atEntry) (load_readable_word s 1 0 8 headGrant)
      (ldr64_effect base s 1 0 8 headGrant)
  have firstPC : first.pc = base + 4#64 := by
    change s.pc + 4#64 = _
    rw [atEntry]
  let second := (first.writeReg64 .x2 (endpoint + 16)).advancePC
  have address : StepAt base stop 1 first second :=
    stepAt 1 (live.keep readFamily.kept) firstPC (neutral rfl) (add64_effect base first .x2 .x0 16)
  have secondPC : second.pc = base + 8#64 := by
    change first.pc + 4#64 = _
    rw [firstPC, BitVec.add_assoc]
    rfl
  have before := readFamily.segment.trans address.segment
  have ready := live.keep before.keep
  have cmp : (program base).evalInst instructions[2]! second = compared64 second family 4 :=
    cmp64_immediate base second .x1 4
  have sourceRead : s.mem.canRead (endpoint + 16) 16 = true := by
    have sourceGrant := readable_slice (skip := 8) (width := 16) metadataGrant (by decide)
    change s.mem.canRead ((endpoint + 8#64) + 8#64) 16 = true at sourceGrant
    rwa [BitVec.add_assoc] at sourceGrant
  have reader : TraceReads
      (([observe s instructions[0]!] ++ [observe first instructions[1]!]) ++
        [observe second instructions[2]!, observe (compared64 second family 4) instructions[3]!])
      (endpointLoans endpoint) := by
    intro event member a w touch
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (rfl | rfl) | rfl | rfl
    · have pair : some (endpoint + 8#64, 8) = some (a, w) := touch
      cases pair
      exact List.mem_cons_self
    · contradiction
    · contradiction
    · contradiction
  change TailResult base stop s (classifyBranches family (addressBytes s.mem endpoint)) 33
    (plan family (addressBytes s.mem endpoint)).slots (endpointLoans endpoint)
    (publicReads endpoint family (addressBytes s.mem endpoint))
  by_cases ip4 : family = 4#64
  · have test := branchStep64 2 3 ready secondPC rfl family 4 100 true true cmp rfl rfl
      (by simp [ip4])
    let next := branch64 second family 4 100 true
    have nextPC : next.pc = base + 112#64 := by
      rw [branch64_pc, secondPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have steps := before.trans test
    have firstGrant : next.mem.canRead (next.readReg64 .x2) 1 = true := by
      simpa using readable_slice (skip := 0) (width := 1) sourceRead (by decide)
    have secondGrant : next.mem.canRead (next.readReg64 .x2 + 1) 1 = true :=
      readable_slice (skip := 1) (width := 1) sourceRead (by decide)
    have body := v4_body (live.keep steps.keep) nextPC firstGrant secondGrant ((kept_link steps.keep).trans link)
    have firstByte : (addressBytes s.mem endpoint).firstByte = next.mem.read8 (next.readReg64 .x2) :=
      memory_byte0 s.mem (endpoint + 16)
    have secondByte : (addressBytes s.mem endpoint).secondByte = next.mem.read8 (next.readReg64 .x2 + 1) :=
      memory_byte1 s.mem (endpoint + 16)
    rw [classifyBranches, plan, publicReads, if_pos ip4, firstByte, secondByte]
    simp only [if_pos ip4, Plan.prepend, v4Reads]
    have reads : ∀ r ∈ [(next.readReg64 .x2, 1), (next.readReg64 .x2 + 1#64, 1)],
        r ∈ endpointLoans endpoint := by
      change ∀ r ∈ [(endpoint + 16#64, 1), (endpoint + 16#64 + 1#64, 1)], r ∈ endpointLoans endpoint
      simp only [endpointLoans, v6Loans, List.mem_cons, List.not_mem_nil, or_false]
      intro r known
      rcases known with rfl | rfl <;> simp
    exact ((body.widen reads).prefix steps reader).weaken (by change 20 ≤ 33; decide)
  · have test := branchStep64 2 3 ready secondPC rfl family 4 100 true false cmp rfl rfl
      (by simp [ip4])
    let next := branch64 second family 4 100 false
    have nextPC : next.pc = base + 16#64 := by
      rw [branch64_pc, secondPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have steps := before.trans test
    have body := v6_body (live.keep steps.keep) nextPC sourceRead ((kept_link steps.keep).trans link)
    have words : AddressBytes.mk (next.mem.read64 (next.readReg64 .x2)) (next.mem.read64 (next.readReg64 .x2 + 8)) =
        addressBytes s.mem endpoint := by
      change AddressBytes.mk (s.mem.read64 (endpoint + 16)) (s.mem.read64 ((endpoint + 16#64) + 8#64)) = _
      rw [BitVec.add_assoc]
      rfl
    dsimp only at body
    rw [words] at body
    rw [classifyBranches, plan, publicReads, if_neg ip4]
    simp only [if_neg ip4, Plan.prepend]
    have reads : ∀ r ∈ v6Loans (next.readReg64 .x2), r ∈ endpointLoans endpoint :=
      fun r h => List.mem_cons_of_mem _ h
    have body' := (body.widen reads).prefix steps reader
    unfold classifyBranches at body'
    rw [if_neg (by decide : 6#64 ≠ 4#64)] at body'
    exact body'

end Discv5.IPLAN.ARM64
