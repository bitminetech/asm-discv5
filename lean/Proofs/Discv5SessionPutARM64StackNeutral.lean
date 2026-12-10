import Proofs.Discv5SessionPutARM64NativeGrants
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false

def stableSPMode : AddrMode → Bool
  | .PreIndex r _ | .PostIndex r _ => r != .sp
  | _ => true

def stableSP : Instr → Bool
  | .adr _ rd _ | .addSubImm _ _ rd _ _ _ | .moveWide _ _ rd _ _ |
    .bitfield _ _ rd _ _ _ | .logicalShift _ _ rd _ _ _ _ |
    .addSubShift _ _ rd _ _ _ _ | .condSelect _ _ rd _ _ _ |
    .dataProc2 _ _ rd _ _ | .dataProc3 _ _ rd _ _ _ => rd != .sp
  | .ldr _ _ _ rt m => rt != .sp && stableSPMode m
  | .str _ _ m => stableSPMode m
  | .ldp _ _ a b m => a != .sp && b != .sp && stableSPMode m
  | .stp _ _ _ m => stableSPMode m
  | .b .. | .bl .. | .bCond .. | .cbz .. | .ret .. => true
  | _ => false

@[simp] theorem safe_writeSP (s : State) (r : Reg) (v : BitVec 64)
    (h : (r != .sp) = true) :
    (s.writeReg64 r v).readReg64 .sp = s.readReg64 .sp := by
  cases r with
  | gpr idx => rfl
  | sp => cases h
  | xzr => rfl

@[simp] theorem safe_write_widthSP (s : State) (w : Width) (r : Reg) (v : BitVec 64)
    (h : (r != .sp) = true) :
    (s.writeReg w r v).readReg64 .sp = s.readReg64 .sp := by
  exact safe_writeSP s r _ h

@[simp] theorem readSP_setPC (s : State) (v : Address) : (s.setPC v).readReg64 .sp = s.readReg64 .sp := rfl
@[simp] theorem readSP_advance (s : State) : s.advancePC.readReg64 .sp = s.readReg64 .sp := rfl
@[simp] theorem readSP_status (s : State) (v : ExecStatus) : (s.setStatus v).readReg64 .sp = s.readReg64 .sp := rfl
@[simp] theorem readSP_mem (s : State) (v : Memory) : (s.setMem v).readReg64 .sp = s.readReg64 .sp := rfl
@[simp] theorem readSP_pstate (s : State) (v : PState) : (s.setPState v).readReg64 .sp = s.readReg64 .sp := rfl

@[simp] theorem safe_lrSP (s : State) (v : BitVec 64) :
    (s.writeReg64 .lr v).readReg64 .sp = s.readReg64 .sp := safe_writeSP s .lr v (by decide)

@[simp] theorem readSP_if (p : Prop) [Decidable p] (a b : State) :
    (if p then a else b).readReg64 .sp = if p then a.readReg64 .sp else b.readReg64 .sp := by split <;> rfl

theorem stableSP_effect (base : Address) (s : State) (i : Instr)
    (safe : stableSP i = true) :
    ((program base).evalInst i s).readReg64 .sp = s.readReg64 .sp := by
  cases i <;> simp only [stableSP, Bool.and_eq_true] at safe <;> try contradiction
  case ldr w sz signed rt m =>
    cases m <;> simp only [stableSPMode] at safe
    all_goals simp only [Program.evalInst,execInstWithSvc]
    all_goals try simp only [execAddSubImm,execMoveWide,execBitfield,execLogicalShift,
      execAddSubShift,execCondSelect,execDataProc2,execDataProc3,execLdr,execStr,execLdp,execStp,evalAddrMode]
    all_goals simp_all only [readSP_if,ite_self,readSP_advance,readSP_setPC,readSP_status,readSP_mem,readSP_pstate,safe_writeSP,safe_write_widthSP,safe_lrSP, Bool.and_eq_true, true_and, and_true]
    all_goals try (repeat' split <;> simp_all only [readSP_advance,readSP_setPC,readSP_status,readSP_mem,readSP_pstate,safe_writeSP,safe_write_widthSP,safe_lrSP, Bool.and_eq_true, true_and, and_true])
  case str sz rt m =>
    cases m <;> simp only [stableSPMode] at safe
    all_goals simp only [Program.evalInst,execInstWithSvc]
    all_goals try simp only [execAddSubImm,execMoveWide,execBitfield,execLogicalShift,
      execAddSubShift,execCondSelect,execDataProc2,execDataProc3,execLdr,execStr,execLdp,execStp,evalAddrMode]
    all_goals simp_all only [readSP_if,ite_self,readSP_advance,readSP_setPC,readSP_status,readSP_mem,readSP_pstate,safe_writeSP,safe_write_widthSP,safe_lrSP, Bool.and_eq_true, true_and, and_true]
    all_goals try (repeat' split <;> simp_all only [readSP_advance,readSP_setPC,readSP_status,readSP_mem,readSP_pstate,safe_writeSP,safe_write_widthSP,safe_lrSP, Bool.and_eq_true, true_and, and_true])
  case ldp w signed rt1 rt2 m =>
    cases m <;> simp only [stableSPMode] at safe
    all_goals simp only [Program.evalInst,execInstWithSvc]
    all_goals try simp only [execAddSubImm,execMoveWide,execBitfield,execLogicalShift,
      execAddSubShift,execCondSelect,execDataProc2,execDataProc3,execLdr,execStr,execLdp,execStp,evalAddrMode]
    all_goals simp_all only [readSP_if,ite_self,readSP_advance,readSP_setPC,readSP_status,readSP_mem,readSP_pstate,safe_writeSP,safe_write_widthSP,safe_lrSP, Bool.and_eq_true, true_and, and_true]
    all_goals try (repeat' split <;> simp_all only [readSP_advance,readSP_setPC,readSP_status,readSP_mem,readSP_pstate,safe_writeSP,safe_write_widthSP,safe_lrSP, Bool.and_eq_true, true_and, and_true])
  case stp w rt1 rt2 m =>
    cases m <;> simp only [stableSPMode] at safe
    all_goals simp only [Program.evalInst,execInstWithSvc]
    all_goals try simp only [execAddSubImm,execMoveWide,execBitfield,execLogicalShift,
      execAddSubShift,execCondSelect,execDataProc2,execDataProc3,execLdr,execStr,execLdp,execStp,evalAddrMode]
    all_goals simp_all only [readSP_if,ite_self,readSP_advance,readSP_setPC,readSP_status,readSP_mem,readSP_pstate,safe_writeSP,safe_write_widthSP,safe_lrSP, Bool.and_eq_true, true_and, and_true]
    all_goals try (repeat' split <;> simp_all only [readSP_advance,readSP_setPC,readSP_status,readSP_mem,readSP_pstate,safe_writeSP,safe_write_widthSP,safe_lrSP, Bool.and_eq_true, true_and, and_true])
  all_goals simp only [Program.evalInst,execInstWithSvc]
  all_goals try simp only [execAddSubImm,execMoveWide,execBitfield,execLogicalShift,
      execAddSubShift,execCondSelect,execDataProc2,execDataProc3,execLdr,execStr,execLdp,execStp,evalAddrMode]
  all_goals simp_all only [readSP_if,ite_self,readSP_advance,readSP_setPC,readSP_status,readSP_mem,readSP_pstate,safe_writeSP,safe_write_widthSP,safe_lrSP, Bool.and_eq_true, true_and, and_true]
  all_goals try (repeat' split <;> simp_all only [readSP_advance,readSP_setPC,readSP_status,readSP_mem,readSP_pstate,safe_writeSP,safe_write_widthSP,safe_lrSP, Bool.and_eq_true, true_and, and_true])



def stackInstructionSafe (i : Instr) : Bool :=
  stableSP i ||
  (i == .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) ||
  (i == .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96))

theorem linked_stack_instruction (i : Instr)
    (member : i ∈ instructions ∨ findLinkedInstruction i ∨ i ∈ Discv5.Copy.ARM64.instructions) :
    stackInstructionSafe i = true := by
  have a : instructions.all stackInstructionSafe = true := by decide +kernel
  have b : Discv5.SessionFind.ARM64.instructions.all stackInstructionSafe = true := by decide +kernel
  have c : Discv5.Model.ByteEqual.ARM64.instructions.all stackInstructionSafe = true := by decide +kernel
  have d : Discv5.Copy.ARM64.instructions.all stackInstructionSafe = true := by decide +kernel
  rcases member with h | h | h
  · exact List.all_eq_true.mp a i h
  · rcases h with h | h
    · exact List.all_eq_true.mp b i h
    · exact List.all_eq_true.mp c i h
  · exact List.all_eq_true.mp d i h

theorem stack_push_step (base : Address) (s : State)
    (live : ((program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s).status = .Running) :
    ((program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s).sp = s.sp - 96#64 := by
  simp only [Program.evalInst, execInstWithSvc, execStp, evalAddrMode] at live ⊢
  split at live <;> simp_all [State.setStatus, State.setMem, State.advancePC, State.writeReg64, State.readReg64]
  split at live <;> simp_all [State.setStatus, State.setMem, State.advancePC, State.writeReg64, State.readReg64, State.writeReg, BitVec.sub_eq_add_neg]

theorem stack_pop_step (base : Address) (s : State)
    (live : ((program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s).status = .Running) :
    ((program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s).sp = s.sp + 96#64 := by
  simp only [Program.evalInst, execInstWithSvc, execLdp, evalAddrMode] at live ⊢
  split at live <;> simp_all [State.setStatus, State.setMem, State.advancePC, State.writeReg64, State.readReg64]
  split at live <;> simp_all [State.setStatus, State.setMem, State.advancePC, State.writeReg64, State.readReg64, State.writeReg, BitVec.sub_eq_add_neg]

theorem linked_stack_step (base : Address) (s : State) (i : Instr)
    (member : i ∈ instructions ∨ findLinkedInstruction i ∨ i ∈ Discv5.Copy.ARM64.instructions)
    (live : ((program base).evalInst i s).status = .Running) :
    ((program base).evalInst i s).sp = s.sp ∨
    ((program base).evalInst i s).sp = s.sp - 96#64 ∨
    ((program base).evalInst i s).sp = s.sp + 96#64 := by
  have h := linked_stack_instruction i member
  simp only [stackInstructionSafe, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (neutral | push) | pop
  · left
    simpa [State.readReg64] using stableSP_effect base s i neutral
  · subst i; exact Or.inr (Or.inl (stack_push_step base s live))
  · subst i; exact Or.inr (Or.inr (stack_pop_step base s live))

/-- A linked instruction that does not observe a frame pair leaves SP fixed. -/
theorem linked_nonframe_stack (base : Address) (s : State) (i : Instr)
    (member : i ∈ instructions ∨ findLinkedInstruction i ∨ i ∈ Discv5.Copy.ARM64.instructions)
    (noWrite : (observe s i).write = none)
    (noPairRead : ∀ p, (observe s i).read ≠ some (p,16)) :
    ((program base).evalInst i s).sp = s.sp := by
  have h := linked_stack_instruction i member
  simp only [stackInstructionSafe, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (neutral | push) | pop
  · simpa [State.readReg64] using stableSP_effect base s i neutral
  · subst i
    simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe] at noWrite
  · subst i
    have bad := noPairRead s.sp
    simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,evalAddrMode,State.readReg64] at bad

theorem linked_framequiet_stack (base : Address) (s : State) (i : Instr)
    (member : i ∈ instructions ∨ findLinkedInstruction i ∨ i ∈ Discv5.Copy.ARM64.instructions)
    (noPush : (observe s i).write ≠ some (s.sp - 96#64,16))
    (noPop : (observe s i).read ≠ some (s.sp,16)) :
    ((program base).evalInst i s).sp = s.sp := by
  have h := linked_stack_instruction i member
  simp only [stackInstructionSafe, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (neutral | push) | pop
  · simpa [State.readReg64] using stableSP_effect base s i neutral
  · subst i
    simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,
      evalAddrMode,State.readReg64,BitVec.sub_eq_add_neg] at noPush
  · subst i
    simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,
      evalAddrMode,State.readReg64] at noPop

theorem parent_replay_split {base stop : Address} {s t : State} {xs : List Access}
    (run : Replay base stop s xs t) (n : Nat) (bound : n ≤ xs.length) :
    ∃ u, Replay base stop s (xs.take n) u ∧ Replay base stop u (xs.drop n) t := by
  induction run generalizing n with
  | done =>
    have : n = 0 := by simpa using bound
    subst n
    exact ⟨_,.done _,.done _⟩
  | @next current final i tail live away fetched rest ih =>
    cases n with
    | zero => exact ⟨current,.done _,by simpa using Replay.next live away fetched rest⟩
    | succ n =>
      obtain ⟨u,first,last⟩ := ih n (by simpa using bound)
      exact ⟨u,by simpa using Replay.next live away fetched first,by simpa using last⟩

theorem PatchClassified.take_prefix {base stop : Address} {s t : State} {events : List Access}
    (run : PatchClassified base stop s events t) (n : Nat) (bound : n ≤ events.length) :
    ∃ u, PatchClassified base stop s (events.take n) u ∧ PatchClassified base stop u (events.drop n) t := by
  induction run generalizing n with
  | done =>
    have : n = 0 := by simpa using bound
    subst n
    exact ⟨_,.done _,.done _⟩
  | @next current final i tail live away fetched member supported agree rest ih =>
    cases n with
    | zero => exact ⟨current,.done _,by simpa using PatchClassified.next live away fetched member supported agree rest⟩
    | succ n =>
      obtain ⟨u,first,last⟩ := ih n (by simpa using bound)
      exact ⟨u,by simpa using PatchClassified.next live away fetched member supported agree first,by simpa using last⟩

theorem PatchClassified.bounded_suffix {base stop : Address} {s u t : State} {events prior : List Access}
    (whole : PatchClassified base stop s events t) (segment : Replay base stop s prior u)
    (bound : prior.length ≤ events.length) : PatchClassified base stop u (events.drop prior.length) t := by
  induction whole generalizing prior u with
  | done =>
    cases segment with
    | done => exact .done _
    | next live away fetched more => simp at bound
  | @next current final i trace live away fetch member supported agree rest ih =>
    cases segment with
    | done => exact .next live away fetch member supported agree rest
    | @next current other j seen live' away' fetch' more =>
      have eq : i = j := Option.some.inj (fetch.symm.trans fetch')
      subst j
      simpa using ih more (by simpa using bound)

theorem parent_framequiet_bounded_prefix {base stop : Address} {s t u : State} {events prior : List Access}
    (run : PatchClassified base stop s events t)
    (safe : ∀ e ∈ events, e.write ≠ some (s.sp-96#64,16) ∧ e.read ≠ some (s.sp,16))
    (segment : Replay base stop s prior u) (bound : prior.length ≤ events.length) : u.sp = s.sp := by
  induction run generalizing prior u with
  | done =>
    cases segment with
    | done => rfl
    | next live away fetched more => simp at bound
  | @next current final i tail live away fetch member supported agree rest ih =>
    cases segment with
    | done => rfl
    | @next current other j seen live' away' fetch' more =>
      have eq : i = j := Option.some.inj (fetch.symm.trans fetch')
      subst j
      have head := safe (observe current i) (by simp)
      have next := linked_framequiet_stack base current i member head.1 head.2
      have tailSafe : ∀ e ∈ tail, e.write ≠ some (((program base).evalInst i current).sp-96#64,16) ∧
          e.read ≠ some (((program base).evalInst i current).sp,16) := by
        rw [next]
        intro e he; exact safe e (by simp [he])
      exact (ih tailSafe more (by simpa using bound)).trans next

theorem find_replay_split {base stop : Address} {s t : State}
    {xs : List Discv5.SessionFind.ARM64.Access}
    (run : Discv5.SessionFind.ARM64.Replay base stop s xs t) (n : Nat) (bound : n ≤ xs.length) :
    ∃ u, Discv5.SessionFind.ARM64.Replay base stop s (xs.take n) u ∧
      Discv5.SessionFind.ARM64.Replay base stop u (xs.drop n) t := by
  induction run generalizing n with
  | done =>
    have : n = 0 := by simpa using bound
    subst n
    exact ⟨_,.done _,.done _⟩
  | @next current final i tail live away fetched rest ih =>
    cases n with
    | zero => exact ⟨current,.done _,by simpa using Discv5.SessionFind.ARM64.Replay.next live away fetched rest⟩
    | succ n =>
      obtain ⟨u,first,last⟩ := ih n (by simpa using bound)
      exact ⟨u,by simpa using Discv5.SessionFind.ARM64.Replay.next live away fetched first,by simpa using last⟩

theorem find_replay_same_length {base stop : Address} {s t u : State}
    {xs ys : List Discv5.SessionFind.ARM64.Access}
    (a : Discv5.SessionFind.ARM64.Replay base stop s xs t)
    (b : Discv5.SessionFind.ARM64.Replay base stop s ys u)
    (len : xs.length = ys.length) : t = u := by
  induction a generalizing ys u with
  | done => cases b with | done => rfl | next live away fetched more => simp at len
  | @next current final i tail live away fetched rest ih =>
    cases b with
    | done => simp at len
    | @next current other j seen live' away' fetched' more =>
      have eq : i = j := Option.some.inj (fetched.symm.trans fetched')
      subst j
      exact ih more (by simpa using len)

theorem FindClassified.take_prefix {base stop : Address} {s t : State}
    {events : List Discv5.SessionFind.ARM64.Access}
    (run : FindClassified base stop s events t) (n : Nat) (bound : n ≤ events.length) :
    ∃ u, FindClassified base stop s (events.take n) u ∧ FindClassified base stop u (events.drop n) t := by
  induction run generalizing n with
  | done =>
    have : n = 0 := by simpa using bound
    subst n
    exact ⟨_,.done _,.done _⟩
  | @next current final i tail live away fetched member rest ih =>
    cases n with
    | zero => exact ⟨current,.done _,by simpa using FindClassified.next live away fetched member rest⟩
    | succ n =>
      obtain ⟨u,first,last⟩ := ih n (by simpa using bound)
      exact ⟨u,by simpa using FindClassified.next live away fetched member first,by simpa using last⟩

theorem FindClassified.bounded_suffix {base stop : Address} {s u t : State}
    {events prior : List Discv5.SessionFind.ARM64.Access}
    (whole : FindClassified base stop s events t)
    (segment : Discv5.SessionFind.ARM64.Replay base stop s prior u)
    (bound : prior.length ≤ events.length) :
    FindClassified base stop u (events.drop prior.length) t := by
  induction whole generalizing prior u with
  | done =>
    cases segment with
    | done => exact .done _
    | next live away fetched more => simp at bound
  | @next current final i trace live away fetch member rest ih =>
    cases segment with
    | done => exact .next live away fetch member rest
    | @next current other j seen live' away' fetch' more =>
      have eq : i = j := Option.some.inj (fetch.symm.trans fetch')
      subst j
      simpa using ih more (by simpa using bound)

theorem find_framequiet_bounded_prefix {base stop : Address} {s t u : State}
    {events prior : List Discv5.SessionFind.ARM64.Access}
    (run : FindClassified base stop s events t)
    (safe : ∀ e ∈ events, e.write ≠ some (s.sp-96#64,16) ∧ e.read ≠ some (s.sp,16))
    (segment : Discv5.SessionFind.ARM64.Replay base stop s prior u)
    (bound : prior.length ≤ events.length) : u.sp = s.sp := by
  induction run generalizing prior u with
  | done =>
    cases segment with
    | done => rfl
    | next live away fetched more => simp at bound
  | @next current final i tail live away fetch member rest ih =>
    cases segment with
    | done => rfl
    | @next current other j seen live' away' fetch' more =>
      have eq : i = j := Option.some.inj (fetch.symm.trans fetch')
      subst j
      have head := safe (Discv5.SessionFind.ARM64.observe current i) (by simp)
      have agree := find_observation_agrees current i member
      have next := linked_framequiet_stack base current i (Or.inr (Or.inl member))
        (by simpa [agree] using head.1) (by simpa [agree] using head.2)
      have eval : (program base).evalInst i current = (Discv5.SessionFind.ARM64.program base).evalInst i current := by rfl
      rw [eval] at next
      have tailSafe : ∀ e ∈ tail, e.write ≠ some (((Discv5.SessionFind.ARM64.program base).evalInst i current).sp-96#64,16) ∧
          e.read ≠ some (((Discv5.SessionFind.ARM64.program base).evalInst i current).sp,16) := by
        rw [next]
        intro e he; exact safe e (by simp [he])
      exact (ih tailSafe more (by simpa using bound)).trans next

theorem parent_nonpair_bounded_prefix {base stop : Address} {s t u : State} {events prior : List Access}
    (run : PatchClassified base stop s events t)
    (safe : ∀ e ∈ events, (∀ p, e.write ≠ some (p,16)) ∧ ∀ p, e.read ≠ some (p,16))
    (segment : Replay base stop s prior u) (bound : prior.length ≤ events.length) : u.sp = s.sp := by
  induction run generalizing prior u with
  | done =>
    cases segment with
    | done => rfl
    | next live away fetched more => simp at bound
  | @next current final i tail live away fetch member supported agree rest ih =>
    cases segment with
    | done => rfl
    | @next current other j seen live' away' fetch' more =>
      have eq : i = j := Option.some.inj (fetch.symm.trans fetch')
      subst j
      have head := safe (observe current i) (by simp)
      have next := linked_framequiet_stack base current i member (head.1 _) (head.2 _)
      exact (ih (fun e he => safe e (by simp [he])) more (by simpa using bound)).trans next

theorem classified_nonframe_stack {base stop : Address} {s t : State} {events : List Access}
    (run : PatchClassified base stop s events t)
    (safe : ∀ e ∈ events, e.write = none ∧ ∀ p, e.read ≠ some (p,16)) : t.sp = s.sp := by
  induction run with
  | done => rfl
  | @next current final i tail live away fetch member supported agree rest ih =>
    have head := safe (observe current i) (by simp)
    have next := linked_nonframe_stack base current i member head.1 head.2
    exact (ih (fun e he => safe e (by simp [he]))).trans next

theorem classified_nonframe_prefix {base stop : Address} {s t u : State} {events prior : List Access}
    (run : PatchClassified base stop s events t) (atStop : t.pc = stop)
    (safe : ∀ e ∈ events, e.write = none ∧ ∀ p, e.read ≠ some (p,16))
    (segment : Replay base stop s prior u) : u.sp = s.sp := by
  induction run generalizing prior u with
  | done =>
    cases segment with
    | done => rfl
    | next live away => exact (away atStop).elim
  | @next current final i tail live away fetch member supported agree rest ih =>
    cases segment with
    | done => rfl
    | @next current other j seen live' away' fetch' more =>
      have eq : i = j := Option.some.inj (fetch.symm.trans fetch')
      subst j
      have head := safe (observe current i) (by simp)
      have next := linked_nonframe_stack base current i member head.1 head.2
      exact (ih atStop (fun e he => safe e (by simp [he])) more).trans next

theorem classified_nonframe_bounded_prefix {base stop : Address} {s t u : State} {events prior : List Access}
    (run : PatchClassified base stop s events t)
    (safe : ∀ e ∈ events, e.write = none ∧ ∀ p, e.read ≠ some (p,16))
    (segment : Replay base stop s prior u) (bound : prior.length ≤ events.length) : u.sp = s.sp := by
  induction run generalizing prior u with
  | done =>
    cases segment with
    | done => rfl
    | next live away fetched more => simp at bound
  | @next current final i tail live away fetch member supported agree rest ih =>
    cases segment with
    | done => rfl
    | @next current other j seen live' away' fetch' more =>
      have eq : i = j := Option.some.inj (fetch.symm.trans fetch')
      subst j
      have head := safe (observe current i) (by simp)
      have next := linked_nonframe_stack base current i member head.1 head.2
      exact (ih (fun e he => safe e (by simp [he])) more (by simpa using bound)).trans next

theorem find_nonframe_bounded_prefix {base stop : Address} {s t u : State}
    {events prior : List Discv5.SessionFind.ARM64.Access}
    (run : FindClassified base stop s events t)
    (safe : ∀ e ∈ events, e.write = none ∧ ∀ p, e.read ≠ some (p,16))
    (segment : Discv5.SessionFind.ARM64.Replay base stop s prior u)
    (bound : prior.length ≤ events.length) : u.sp = s.sp := by
  induction run generalizing prior u with
  | done =>
    cases segment with
    | done => rfl
    | next live away fetched more => simp at bound
  | @next current final i tail live away fetch member rest ih =>
    cases segment with
    | done => rfl
    | @next current other j seen live' away' fetch' more =>
      have eq : i = j := Option.some.inj (fetch.symm.trans fetch')
      subst j
      have head := safe (Discv5.SessionFind.ARM64.observe current i) (by simp)
      have agree := find_observation_agrees current i member
      have next := linked_nonframe_stack base current i (Or.inr (Or.inl member))
        (by simpa [agree] using head.1) (by simpa [agree] using head.2)
      have eval : (program base).evalInst i current = (Discv5.SessionFind.ARM64.program base).evalInst i current := by rfl
      rw [eval] at next
      exact (ih (fun e he => safe e (by simp [he])) more (by simpa using bound)).trans next

theorem select_loan_nonframe {base table scratch : Address} {e : Access}
    (loan : SelectLoan base table scratch e) : e.write = none ∧ ∀ p, e.read ≠ some (p,16) := by
  refine ⟨loan.2.1,?_⟩
  intro p
  rcases loan.2.2 with none | scratchRead | ⟨j,bound,slotRead⟩ <;> simp_all

theorem copy_replay_stack {cb cs : Address} {s t : State} {trace : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay cb cs s trace t)
    (allowed : ∀ e ∈ trace, e.instruction ∈ Discv5.Copy.ARM64.instructions) : t.sp = s.sp := by
  induction run with
  | done => rfl
  | @next current final i tail running inside fetched rest ih =>
    have inst := allowed (Discv5.Copy.ARM64.observe current i) (by simp)
    have instEq : (Discv5.Copy.ARM64.observe current i).instruction = i := by
      unfold Discv5.Copy.ARM64.observe
      repeat split <;> rfl
    rw [instEq] at inst
    have cert : Discv5.Copy.ARM64.instructions.all stableSP = true := by decide +kernel
    have neutral := List.all_eq_true.mp cert i inst
    have effect := stableSP_effect cb current i neutral
    have eval : (program cb).evalInst i current = (Discv5.Copy.ARM64.program cb).evalInst i current := by
      simp only [Discv5.Copy.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at inst
      rcases inst with h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> rfl
    have same : ((Discv5.Copy.ARM64.program cb).evalInst i current).sp = current.sp := by
      rw [← eval]
      simpa [State.readReg64] using effect
    exact (ih (fun e he => allowed e (by simp [he]))).trans same

theorem copy_replay_prefix_mem {cb cs : Address} {s t u : State}
    {trace prior : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay cb cs s trace t) (atStop : t.pc = cs)
    (segment : Discv5.Copy.ARM64.Replay cb cs s prior u) :
    ∀ e ∈ prior, e ∈ trace := by
  induction run generalizing prior u with
  | done =>
    cases segment with
    | done => simp
    | next live away => exact (away atStop).elim
  | @next current final i tail live away fetch rest ih =>
    cases segment with
    | done => simp
    | @next current other j seen live' away' fetch' more =>
      have eq : i = j := Option.some.inj (fetch.symm.trans fetch')
      subst j
      intro e member
      simp only [List.mem_cons] at member ⊢
      rcases member with h | h
      · exact Or.inl h
      · exact Or.inr (ih atStop more e h)

theorem checked_copy_prefix_stack {s t u : State}
    {trace prior : List Discv5.Copy.ARM64.Observation}
    (entry : Discv5.Copy.ARM64.Entry s) (done : Discv5.Copy.ARM64.Completed s t trace)
    (segment : Discv5.Copy.ARM64.Replay s.pc (Discv5.Copy.ARM64.continuation s) s prior u) : u.sp = s.sp := by
  apply copy_replay_stack segment
  intro e member
  have full := copy_replay_prefix_mem done.1 done.2.1 segment e member
  exact ((ARM64.discv5_copy.equal.memorySafety _ _ _ entry done).1 e full).1

theorem byte_equal_replay_stack {cb : Address} {s t : State}
    {trace : List Discv5.Model.ByteEqual.ARM64.Observation}
    (run : Discv5.Model.ByteEqual.ARM64.Replay cb s trace t) : t.sp = s.sp := by
  induction run with
  | done => rfl
  | @next current final tail site atPC running fetched rest ih =>
    have bound : site.val < Discv5.Model.ByteEqual.ARM64.instructions.length := site.isLt
    have member : Discv5.Model.ByteEqual.ARM64.instructions[site.val]! ∈ Discv5.Model.ByteEqual.ARM64.instructions := by
      rw [getElem!_pos Discv5.Model.ByteEqual.ARM64.instructions site.val bound]
      exact List.getElem_mem bound
    have cert : Discv5.Model.ByteEqual.ARM64.instructions.all stableSP = true := by decide +kernel
    have neutral := List.all_eq_true.mp cert _ member
    have effect := stableSP_effect cb current _ neutral
    have eval : (program cb).evalInst Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current =
        (Discv5.Model.ByteEqual.ARM64.program cb).evalInst Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current := by
      have ix : site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨ site.val = 4 ∨ site.val = 5 ∨
          site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨ site.val = 9 ∨ site.val = 10 := by omega
      rcases ix with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
      all_goals rw [eq]; rfl
    have same : ((Discv5.Model.ByteEqual.ARM64.program cb).evalInst Discv5.Model.ByteEqual.ARM64.instructions[site.val]! current).sp = current.sp := by
      rw [← eval]
      simpa [State.readReg64] using effect
    exact ih.trans same

theorem entry_stack_lower {base stop : Address} {s : State}
    (entry : Discv5.SessionPut.ExpectedARM64.EntryPolicy base stop s) :
    192 ≤ s.sp.toNat := by
  have h := entry.findEntry.stackLower
  change 96 ≤ (s.sp - 96#64).toNat at h
  have lower := entry.lower
  have lim := s.sp.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h
  omega

end Discv5.SessionPut.ARM64
