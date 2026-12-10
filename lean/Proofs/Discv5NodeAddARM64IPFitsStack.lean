import Proofs.Discv5NodeAddARM64StackBound

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

theorem _root_.Discv5.IPFits.ARM64.Replay.singleton_nested {base child stop outer anchor : Address} {s t : State} {event : Discv5.IPFits.ARM64.Access}
    (run : Discv5.IPFits.ARM64.Replay child stop s [event] t) (before : NestedSP anchor s)
    (after : NestedSP anchor t) (away : event.pc ≠ outer) :
    NestedRetires base outer anchor 1 s t := by
  cases run with
  | @next current final i trace live inside fetched valid tail =>
    cases tail with
    | done =>
      have fetch : (program base).fetchMem s.mem s.pc = some i := by
        simpa [program,Discv5.IPFits.ARM64.program,Program.fetchMem,Program.externAt?,
          Program.hookAtOff?,Program.ofWords] using fetched
      have noStop : s.pc ≠ outer := by
        have h := away
        simp only [Discv5.IPFits.ARM64.observe,Discv5.Bucket.ARM64.observe] at h
        repeat' split at h <;> simp_all
      exact .next _ live noStop fetch before (.done _ after)

theorem _root_.Discv5.IPFits.ARM64.Replay.suffix_aux {base stop : Address} {s u t : State}
    {left right events : List Discv5.IPFits.ARM64.Access}
    (head : Discv5.IPFits.ARM64.Replay base stop s left u)
    (whole : Discv5.IPFits.ARM64.Replay base stop s events t) (eq : events = left ++ right) :
    Discv5.IPFits.ARM64.Replay base stop u right t := by
  induction head generalizing t events with
  | done =>
    simp only [List.nil_append] at eq
    subst events
    exact whole
  | @next current middle i trace live inside fetched valid rest ih =>
    cases whole with
    | done => simp at eq
    | @next _ _ j trace' _ _ fetched' _ tail =>
      have same : i = j := Option.some.inj (fetched.symm.trans fetched')
      subst j
      have tails : trace' = trace ++ right := (List.cons.inj eq).2
      exact ih tail tails

theorem _root_.Discv5.IPFits.ARM64.Replay.suffix {base stop : Address} {s u t : State}
    {left right : List Discv5.IPFits.ARM64.Access}
    (head : Discv5.IPFits.ARM64.Replay base stop s left u)
    (whole : Discv5.IPFits.ARM64.Replay base stop s (left ++ right) t) :
    Discv5.IPFits.ARM64.Replay base stop u right t :=
  head.suffix_aux whole rfl

theorem _root_.Discv5.IPFits.ARM64.Replay.toRetires {base child stop outer : Address} {s t : State}
    {events : List Discv5.IPFits.ARM64.Access}
    (run : Discv5.IPFits.ARM64.Replay child stop s events t)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    RetiresUntil (program base) (fun st => st.pc = outer) events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched valid tail ih =>
    have noStop : current.pc ≠ outer := by
      have h := away (Discv5.IPFits.ARM64.observe current i) (by simp)
      simp only [Discv5.IPFits.ARM64.observe,Discv5.Bucket.ARM64.observe] at h
      repeat' split at h <;> simp_all
    have fetch : (program base).fetchMem current.mem current.pc = some i := by
      simpa [program,Discv5.IPFits.ARM64.program,Program.fetchMem,Program.externAt?,
        Program.hookAtOff?,Program.ofWords] using fetched
    have equal : (Discv5.IPFits.ARM64.program child).evalInst i current = (program base).evalInst i current := rfl
    rw [equal] at tail ih
    exact .next noStop (.exec live fetch) (ih (fun event member => away event (by simp [member])))

set_option maxHeartbeats 900000 in
theorem lan_instruction_handler (base child : Address) (s : State) (i : Instr)
    (member : i ∈ Discv5.IPLAN.ARM64.instructions) :
    (program base).evalInst i s = (Discv5.IPLAN.ARM64.program child).evalInst i s := by
  simp only [Discv5.IPLAN.ARM64.instructions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem lan_stable_retires {base child stop outer : Address} {origin s t : State}
    {events : List Discv5.IPLAN.ARM64.Observation}
    (run : Discv5.IPLAN.ARM64.Replay child stop s events t)
    (memory : s.mem = origin.mem)
    (grants : ∀ event ∈ events, Discv5.IPLAN.ARM64.Granted origin event)
    (away : ∀ event ∈ events, event.pc ≠ outer) :
    SPStableRetires base outer events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final i trace live inside fetched tail ih =>
    have permitted := grants (Discv5.IPLAN.ARM64.observe current i) (by simp)
    have member : i ∈ Discv5.IPLAN.ARM64.instructions := permitted.1
    have read : Discv5.IPLAN.ARM64.ReadGranted current i := by
      intro address width seen
      rw [memory]
      exact (permitted.2.2 address width seen).2
    have frame := Discv5.IPLAN.ARM64.leaf_frame child current i member read
    have stable : ((program base).evalInst i current).sp = current.sp := by
      rw [lan_instruction_handler base child current i member]
      simpa only [Discv5.IPLAN.ARM64.kept] using congrArg State.sp frame
    have memory' : ((Discv5.IPLAN.ARM64.program child).evalInst i current).mem = origin.mem := by
      exact (congrArg State.mem frame).trans memory
    have fetch : (program base).fetchMem current.mem current.pc = some i := by
      simpa [program,Discv5.IPLAN.ARM64.program,Program.fetchMem,Program.externAt?,
        Program.hookAtOff?,Program.ofWords] using fetched
    have noStop : current.pc ≠ outer := away (Discv5.IPLAN.ARM64.observe current i) (by simp)
    have remaining := ih memory' (fun event member => grants event (by simp [member]))
      (fun event member => away event (by simp [member]))
    rw [lan_instruction_handler base child current i member] at stable
    have op := lan_instruction_handler base child current i member
    rw [← op] at remaining
    rw [← op] at stable
    exact .next i live noStop fetch stable remaining

private theorem branch_sp (base : Address) (s : State) (off : BitVec 64) :
    ((program base).evalInst (.b off) s).sp = s.sp := rfl

private theorem prefix_sp_0 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[0]! s).sp = s.sp := by
  rfl

private theorem prefix_sp_1 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[1]! s).sp = s.sp := by
  rfl

private theorem prefix_sp_2 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[2]! s).sp = s.sp := by
  change (if ConditionHolds .CC s.pstate then s.setPC (s.pc + 28) else s.advancePC).sp = s.sp
  split <;> rfl

private theorem prefix_sp_3 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[3]! s).sp = s.sp := by
  change ((program base).evalInst (Discv5.Model.PrefixEqual.ARM64.leftLoad (.PostIndex .x0 1)) s).sp = s.sp
  simp only [Discv5.Model.PrefixEqual.ARM64.leftLoad,Program.evalInst,execInstWithSvc,execLdr,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canRead (s.readReg64 .x0) 1 = true <;>
    simp [granted,State.setStatus,State.writeReg64,State.writeReg,State.advancePC]

private theorem prefix_sp_4 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[4]! s).sp = s.sp := by
  change ((program base).evalInst (Discv5.Model.PrefixEqual.ARM64.rightLoad (.PostIndex .x1 1)) s).sp = s.sp
  simp only [Discv5.Model.PrefixEqual.ARM64.rightLoad,Program.evalInst,execInstWithSvc,execLdr,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canRead (s.readReg64 .x1) 1 = true <;>
    simp [granted,State.setStatus,State.writeReg64,State.writeReg,State.advancePC]

private theorem prefix_sp_5 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[5]! s).sp = s.sp := by
  rfl

private theorem prefix_sp_6 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[6]! s).sp = s.sp := by
  rfl

private theorem prefix_sp_7 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[7]! s).sp = s.sp := by
  rfl

private theorem prefix_sp_8 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[8]! s).sp = s.sp := by
  exact branch_sp base s _

private theorem prefix_sp_9 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[9]! s).sp = s.sp := by
  change (if (s.readReg .W64 (.gpr 2) == 0#64) then s.setPC (s.pc + 32) else s.advancePC).sp = s.sp
  split <;> rfl

private theorem prefix_sp_10 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[10]! s).sp = s.sp := by
  change ((program base).evalInst (Discv5.Model.PrefixEqual.ARM64.leftLoad (.Offset .x0 0)) s).sp = s.sp
  simp only [Discv5.Model.PrefixEqual.ARM64.leftLoad,Program.evalInst,execInstWithSvc,execLdr,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canRead (s.readReg64 .x0) 1 = true <;>
    simp [granted,State.setStatus,State.writeReg64,State.writeReg,State.advancePC]

private theorem prefix_sp_11 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[11]! s).sp = s.sp := by
  change ((program base).evalInst (Discv5.Model.PrefixEqual.ARM64.rightLoad (.Offset .x1 0)) s).sp = s.sp
  simp only [Discv5.Model.PrefixEqual.ARM64.rightLoad,Program.evalInst,execInstWithSvc,execLdr,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode]
  by_cases granted : s.mem.canRead (s.readReg64 .x1) 1 = true <;>
    simp [granted,State.setStatus,State.writeReg64,State.writeReg,State.advancePC]

private theorem prefix_sp_12 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[12]! s).sp = s.sp := by
  rfl

private theorem prefix_sp_13 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[13]! s).sp = s.sp := by
  rfl

private theorem prefix_sp_14 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[14]! s).sp = s.sp := by
  rfl

private theorem prefix_sp_15 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[15]! s).sp = s.sp := by
  rfl

private theorem prefix_sp_16 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[16]! s).sp = s.sp := by
  rfl

private theorem prefix_sp_17 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[17]! s).sp = s.sp := by
  rfl

private theorem prefix_sp_18 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[18]! s).sp = s.sp := by
  rfl

private theorem prefix_sp_19 (base : Address) (s : State) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[19]! s).sp = s.sp := by
  rfl

theorem prefix_instruction_sp (base : Address) (s : State) (site : Fin 20) :
    ((program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[site.val]! s).sp = s.sp := by
  obtain ⟨i,bound⟩ := site
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prefix_sp_0 base s
  · exact prefix_sp_1 base s
  · exact prefix_sp_2 base s
  · exact prefix_sp_3 base s
  · exact prefix_sp_4 base s
  · exact prefix_sp_5 base s
  · exact prefix_sp_6 base s
  · exact prefix_sp_7 base s
  · exact prefix_sp_8 base s
  · exact prefix_sp_9 base s
  · exact prefix_sp_10 base s
  · exact prefix_sp_11 base s
  · exact prefix_sp_12 base s
  · exact prefix_sp_13 base s
  · exact prefix_sp_14 base s
  · exact prefix_sp_15 base s
  · exact prefix_sp_16 base s
  · exact prefix_sp_17 base s
  · exact prefix_sp_18 base s
  · exact prefix_sp_19 base s

theorem prefix_handler (base child : Address) (site : Fin 20) (s : State) :
    (program base).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[site.val]! s =
      (Discv5.Model.PrefixEqual.ARM64.program child).evalInst Discv5.Model.PrefixEqual.ARM64.instructions[site.val]! s := by
  have choices : site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨ site.val = 4 ∨
    site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨ site.val = 9 ∨
    site.val = 10 ∨ site.val = 11 ∨ site.val = 12 ∨ site.val = 13 ∨ site.val = 14 ∨
    site.val = 15 ∨ site.val = 16 ∨ site.val = 17 ∨ site.val = 18 ∨ site.val = 19 := by omega
  rcases choices with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq |
    eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals rw [eq]; rfl

theorem prefix_stable_retires {base child outer : Address} {s t : State}
    {events : List Discv5.Model.PrefixEqual.ARM64.Observation}
    (run : Discv5.Model.PrefixEqual.ARM64.Replay child s events t)
    (away : ∀ event ∈ events, event.1 ≠ outer) :
    SPStableRetires base outer events.length s t := by
  induction run with
  | done => exact .done _
  | @next current final tail site here live fetched rest ih =>
    have fetch : (program base).fetchMem current.mem current.pc = some Discv5.Model.PrefixEqual.ARM64.instructions[site.val]! := by
      simpa [program, Discv5.Model.PrefixEqual.ARM64.program, Program.fetchMem, Program.externAt?,
        Program.hookAtOff?, Program.ofWords] using fetched
    have noStop : current.pc ≠ outer := away (Discv5.Model.PrefixEqual.ARM64.observe Discv5.Model.PrefixEqual.ARM64.instructions[site.val]! current) (by simp)
    have remaining := ih (fun event member => away event (by simp [member]))
    rw [← prefix_handler base child site] at remaining
    exact .next _ live noStop fetch (prefix_instruction_sp base current site) remaining


theorem fits_restore_nested {base outer : Address} {initial first : State}
    (entry : Discv5.IPFits.ARM64.Entry initial)
    (cursor : Discv5.IPFits.ARM64.Cursor initial 66 first) (n : Nat) (fit : n ≤ 5)
    (away : ∀ event ∈ Discv5.IPFits.ARM64.restoreTrace initial n, event.pc ≠ outer) :
    NestedRetires base outer initial.sp n first
      (Discv5.IPFits.ARM64.restoreBody initial first n) := by
  induction n with
  | zero => exact .done _ (Or.inr cursor.sp)
  | succ n ih =>
    have previous := ih (by omega) (fun event member => away event (by simp [Discv5.IPFits.ARM64.restoreTrace,member]))
    have old := Discv5.IPFits.ARM64.popBody entry cursor n (by omega)
    have new := Discv5.IPFits.ARM64.popBody entry cursor (n+1) (by omega)
    have one := old.1.suffix new.1
    have insideA : NestedSP initial.sp (Discv5.IPFits.ARM64.restoreBody initial first n) := Or.inr old.2.sp
    have insideB : NestedSP initial.sp (Discv5.IPFits.ARM64.restoreBody initial first (n+1)) := Or.inr new.2.sp
    have noStop := away (Discv5.IPFits.ARM64.restoreEvent initial n) (by simp [Discv5.IPFits.ARM64.restoreTrace])
    have last := one.singleton_nested (base:=base) (outer:=outer) insideA insideB noStop
    simpa [Nat.add_comm] using previous.append last


theorem fits_saves_nested {base outer : Address} {s : State}
    (entry : Discv5.IPFits.ARM64.Entry s) (n : Nat) (fit : n ≤ 5)
    (away : ∀ event ∈ Discv5.Bucket.ARM64.saveTrace s n, event.pc ≠ outer) :
    NestedRetires base outer s.sp n (Discv5.Bucket.ARM64.pushed s 1) (Discv5.Bucket.ARM64.pushed s (n+1)) := by
  induction n with
  | zero => exact .done _ (Or.inr rfl)
  | succ n ih =>
    have previous := ih (by omega) (fun event member => away event (by simp [Discv5.Bucket.ARM64.saveTrace,member]))
    have step := Discv5.IPFits.ARM64.save_next entry (n+1) (by omega) (by omega)
    have noStop : (s.pc + BitVec.ofNat 64 (4 * (n+2))) ≠ outer := by
      have grant := away ⟨s.pc + BitVec.ofNat 64 (4 * (n+2)), none,
        some ((Discv5.Bucket.ARM64.stack s).base + BitVec.ofNat 64 (16 * (n+1)),16)⟩ (by simp [Discv5.Bucket.ARM64.saveTrace])
      exact grant
    have one := step.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp) (Or.inr rfl) (Or.inr rfl) noStop
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using previous.append one

theorem fits_setup_nested {base outer : Address} {s : State}
    (entry : Discv5.IPFits.ARM64.Entry s)
    (away : ∀ event ∈ Discv5.Bucket.ARM64.setupTrace s, event.pc ≠ outer) :
    NestedRetires base outer s.sp 7 s (Discv5.Bucket.ARM64.pushed s 6) := by
  have first := Discv5.IPFits.ARM64.initial_pair entry
  have second := Discv5.IPFits.ARM64.assign_fp entry
  have noFirst : s.pc ≠ outer := away ⟨s.pc,none,some ((Discv5.Bucket.ARM64.stack s).base,16)⟩ (by simp [Discv5.Bucket.ARM64.setupTrace])
  have noSecond : s.pc + 4#64 ≠ outer := away ⟨s.pc + 4#64,none,none⟩ (by simp [Discv5.Bucket.ARM64.setupTrace])
  have a := first.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp) (Or.inl rfl) (Or.inr rfl) noFirst
  have b := second.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp) (Or.inr rfl) (Or.inr rfl) noSecond
  have c := fits_saves_nested (base:=base) (outer:=outer) entry 5 (by decide)
    (fun event member => away event (by simp [Discv5.Bucket.ARM64.setupTrace,member]))
  exact a.append (b.append c)


end Discv5.NodeAdd.ARM64

namespace Discv5.IPFits.ARM64
open Arm64 Discv5.Baseline Discv5.NodeAdd.ARM64
open Discv5.Bucket.ARM64 (saveOrder savedBytes saved_length slot slot_second saved_pair loadPair load_offset load_last sp_aligned)
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

private theorem stack_topPair {initial s : State} (entry : Entry initial) (cursor : Cursor initial 71 s) :
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc 71, some ((stack initial).base, 16), none⟩]
      (returnReady initial s) := by
  have aligned : s.spAligned = true := sp_aligned (by rw [cursor.sp]; exact stack_aligned entry)
  have left : s.mem.canRead s.sp 8 = true := by
    rw [cursor.mem, cursor.sp]
    have grant := saved_readable entry 6 (k := 0) (by decide)
    change (spilled initial).canRead ((stack initial).base + 0#64) 8 = true at grant
    simpa only [BitVec.add_zero] using grant
  have right : s.mem.canRead (s.sp + 8) 8 = true := by
    rw [cursor.mem, cursor.sp]
    exact saved_readable entry 6 (k := 1) (by decide)
  have effect : (program initial.pc).evalInst instructions[71]! s = returnReady initial s := by
    change (program initial.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s = _
    rw [eval_shared, load_last _ _ aligned left right]
    unfold loadPair
    have restoreSP : s.sp + 96#64 = initial.sp := by
      rw [cursor.sp]
      exact BitVec.sub_add_cancel _ _
    have pair := saved_pair initial 6 (by decide) (k := 0) (by decide)
    have a : (spilled initial).read64 (stack initial).base = initial.readReg64 (.gpr 29) := by
      have x := pair.1
      change (spilled initial).read64 ((stack initial).base + 0#64) = _ at x
      simpa only [BitVec.add_zero] using x
    have b : (spilled initial).read64 ((stack initial).base + 8#64) = returnPC initial := pair.2
    change (((s.writeReg64 .sp (s.sp + 96#64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
      (s.mem.read64 (s.sp + 8#64))).advancePC = _
    rw [restoreSP, cursor.mem, cursor.sp, a, b]
    change _ = _
    have pc := site_add initial.pc 71 72 4#64 rfl
    unfold returnReady
    exact congrArg (fun x : Address => (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29)
      (initial.readReg64 (.gpr 29))).writeReg64 .lr (returnPC initial)).setPC x) (cursor.pc.symm ▸ pc)
  have obs : observe s instructions[71]! = ⟨sitePC initial.pc 71, some ((stack initial).base, 16), none⟩ := by
    change (⟨s.pc, some (s.sp, 16), none⟩ : Access) = _
    rw [cursor.pc, cursor.sp]
  exact cursor.instruction entry effect obs


open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

theorem prepare_nested {base outer : Address} {s : State} (entry : Entry s)
    (away : ∀ e ∈ prepareTrace s, e.pc ≠ outer) :
    ∃ t, NestedRetires base outer s.sp (prepareTrace s).length s t ∧ Cursor s 12 t ∧ Arguments s t := by
  let first := Discv5.Bucket.ARM64.pushed s 6
  have firstCursor : Cursor s 7 first := by
    have stackBase : (Discv5.Bucket.ARM64.stack s).base = (stack s).base := rfl
    have memory : first.mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base
        (Discv5.Bucket.ARM64.savedBytes s 6) := rfl
    have sp : first.sp = (Discv5.Bucket.ARM64.stack s).base := rfl
    have pc : first.pc = sitePC s.pc 7 := rfl
    rw [stackBase] at memory sp
    have running : first.status = .Running := by
      change s.status = .Running
      exact entry.running
    have stored : first.mem = spilled s := by
      unfold spilled
      exact memory
    refine ⟨pc, running, stored, sp, ?_⟩
    refine ⟨?_, ?_⟩
    · unfold first Discv5.Bucket.ARM64.pushed ambient
      rfl
    · intro r keep
      have avoid (h : r = 29#5) : False := by
        subst r
        contradiction
      by_cases zr : r = 31#5
      · subst r
        rfl
      · have neqZero : (r == 31#5) = false := beq_eq_false_iff_ne.mpr zr
        simp only [first, Discv5.Bucket.ARM64.pushed, State.readReg64, State.setPC, State.setMem, State.writeReg64,
          RegFile.read, RegFile.write, neqZero, Bool.false_eq_true, if_false]
        simp
        intro bad
        exact (avoid bad).elim
  obtain ⟨move7, c8⟩ := firstCursor.moveAt (j := 8) entry 28 0 (by decide) (by decide) rfl rfl
  obtain ⟨move8, c9⟩ := c8.moveAt (j := 9) entry 19 1 (by decide) (by decide) rfl rfl
  obtain ⟨move9, c10⟩ := c9.moveAt (j := 10) entry 20 2 (by decide) (by decide) rfl rfl
  obtain ⟨move10, c11⟩ := c10.moveAt (j := 11) entry 21 3 (by decide) (by decide) rfl rfl
  let t8 := writeAt first 28 (first.readReg64 .x0) (sitePC s.pc 8)
  let t9 := writeAt t8 19 (first.readReg64 .x1) (sitePC s.pc 9)
  let t10 := writeAt t9 20 (first.readReg64 .x2) (sitePC s.pc 10)
  let t11 := writeAt t10 21 (first.readReg64 .x3) (sitePC s.pc 11)
  have at11 : Cursor s 11 t11 := c11
  have readable : t11.mem.canRead (context s) 8 = true := by
    rw [at11.mem]
    exact (context_spill entry).1
  obtain ⟨load, c12⟩ := at11.loadWordAt (j := 12) entry 27 28 8 (context s) (by decide) (by decide) rfl readable rfl rfl
  let t12 := writeAt t11 27 (t11.mem.read64 (context s)) (sitePC s.pc 12)
  have at12 : Cursor s 12 t12 := c12
  have baseValue : t12.readReg64 (.gpr 27) = stateBase s := by
    unfold t12
    rw [write_same _ _ _ _ (by decide), at11.mem]
    exact (context_spill entry).2
  have setupAway : ∀ e ∈ Discv5.Bucket.ARM64.setupTrace s, e.pc ≠ outer := by
    intro e member
    exact away e (by simp [prepareTrace,member])
  have setup := fits_setup_nested (base:=base) (outer:=outer) entry setupAway
  have a7 := away (event s.pc 7) (by simp [prepareTrace])
  have a8 := away (event s.pc 8) (by simp [prepareTrace])
  have a9 := away (event s.pc 9) (by simp [prepareTrace])
  have a10 := away (event s.pc 10) (by simp [prepareTrace])
  have a11 := away ⟨sitePC s.pc 11,some (context s,8),none⟩ (by simp [prepareTrace])
  have r7 := move7.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp)
    (Or.inr firstCursor.sp) (Or.inr c8.sp) a7
  have r8 := move8.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp)
    (Or.inr c8.sp) (Or.inr c9.sp) a8
  have r9 := move9.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp)
    (Or.inr c9.sp) (Or.inr c10.sp) a9
  have r10 := move10.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp)
    (Or.inr c10.sp) (Or.inr c11.sp) a10
  have r11 := load.singleton_nested (base:=base) (outer:=outer) (anchor:=s.sp)
    (Or.inr at11.sp) (Or.inr c12.sp) a11
  have combined := setup.append (r7.append (r8.append (r9.append (r10.append r11))))
  refine ⟨t12, ?_, at12, ⟨rfl,rfl,rfl,baseValue⟩⟩
  simpa [prepareTrace,Discv5.Bucket.ARM64.setupTrace,Discv5.Bucket.ARM64.saveTrace] using combined

theorem limits_nested {base outer : Address} {initial s : State} (entry : Entry initial)
    (cursor : Cursor initial 12 s) (args : Arguments initial s)
    (away : ∀ e ∈ limitsTrace initial, e.pc ≠ outer) :
    ∃ t, NestedRetires base outer initial.sp (limitsTrace initial).length s t ∧
      Cursor initial (if limitsDisabled initial then 65 else 16) t ∧ Arguments initial t := by
  let b := stateBase initial + 0x808#64
  let a := stateBase initial + 0x810#64
  have addressB : s.readReg64 (.gpr 27) + 0x808#64 = b := by rw [args.base]
  have grantB : s.mem.canRead b 8 = true := by
    rw [cursor.mem]
    simpa only [b, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      (policy_word entry 0 (by decide)).1
  obtain ⟨readB, c13⟩ := cursor.loadWordAt (j := 13) entry 9 27 0x808 b (by decide)
    (by decide) addressB grantB rfl rfl
  let t13 := writeAt s 9 (s.mem.read64 b) (sitePC initial.pc 13)
  have at13 : Cursor initial 13 t13 := c13
  have args13 : Arguments initial t13 := args.write_scratch 9 _ _ (by decide)
  have addressA : t13.readReg64 (.gpr 27) + 0x810#64 = a := by rw [args13.base]
  have grantA : t13.mem.canRead a 8 = true := by
    rw [at13.mem]
    have move : stateBase initial + 0x808#64 + BitVec.ofNat 64 8 = a := by
      rw [BitVec.add_assoc]
      rfl
    rw [← move]
    exact (policy_word entry 8 (by decide)).1
  obtain ⟨readA, c14⟩ := at13.loadWordAt (j := 14) entry 10 27 0x810 a (by decide)
    (by decide) addressA grantA rfl rfl
  let t14 := writeAt t13 10 (t13.mem.read64 a) (sitePC initial.pc 14)
  have at14 : Cursor initial 14 t14 := c14
  obtain ⟨merge, c15⟩ := at14.orAt (j := 15) entry 9 (.gpr 9) (.gpr 10) (by decide) rfl rfl
  let t15 := writeAt t14 9 (t14.readReg64 (.gpr 9) ||| t14.readReg64 (.gpr 10)) (sitePC initial.pc 15)
  have at15 : Cursor initial 15 t15 := c15
  have args14 : Arguments initial t14 := args13.write_scratch 10 _ _ (by decide)
  have args15 : Arguments initial t15 := args14.write_scratch 9 _ _ (by decide)
  have regB : t14.readReg64 (.gpr 9) = (policy initial).bucketLimit := by
    unfold t14 t13
    rw [write_other _ _ _ _ _ (by decide), write_same _ _ _ _ (by decide), cursor.mem]
    simpa only [policy, b, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      (policy_word entry 0 (by decide)).2
  have regA : t14.readReg64 (.gpr 10) = (policy initial).tableLimit := by
    unfold t14
    rw [write_same _ _ _ _ (by decide), at13.mem]
    have move : stateBase initial + 0x808#64 + BitVec.ofNat 64 8 = a := by
      rw [BitVec.add_assoc]
      rfl
    have word := (policy_word entry 8 (by decide)).2
    change (spilled initial).read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 8) =
      initial.mem.read64 (stateBase initial + 0x808#64 + BitVec.ofNat 64 8) at word
    rw [move] at word
    change (spilled initial).read64 a = initial.mem.read64 a
    exact word
  have zero : (t15.readReg .W64 (.gpr 9) == 0#64) = limitsDisabled initial := by
    change (t15.readReg64 (.gpr 9) == 0#64) = _
    unfold t15
    rw [write_same _ _ _ _ (by decide), regA, regB]
    unfold limitsDisabled
    apply Bool.eq_iff_iff.mpr
    simp [BitVec.or_eq_zero_iff]
  have dest : BitVec.ofNat 64 (4 * (15 : Site).val) +
      (if limitsDisabled initial then 200#64 else 4#64) =
      BitVec.ofNat 64 (4 * (if limitsDisabled initial then (65 : Site) else 16).val) := by
    cases limitsDisabled initial <;> rfl
  obtain ⟨branch, final⟩ := at15.cbzAt entry .W64 9 200 (limitsDisabled initial) rfl zero dest
  have a12 := away ⟨sitePC initial.pc 12,some (b,8),none⟩ (by simp [limitsTrace,b])
  have a13 := away ⟨sitePC initial.pc 13,some (a,8),none⟩ (by simp [limitsTrace,a])
  have a14 := away (event initial.pc 14) (by simp [limitsTrace])
  have a15 := away (event initial.pc 15) (by simp [limitsTrace])
  have r12 := readB.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr cursor.sp) (Or.inr c13.sp) a12
  have r13 := readA.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c13.sp) (Or.inr c14.sp) a13
  have r14 := merge.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c14.sp) (Or.inr c15.sp) a14
  have r15 := branch.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c15.sp) (Or.inr final.sp) a15
  exact ⟨_, r12.append (r13.append (r14.append r15)), final,
    ⟨args15.candidate,args15.bucket,args15.excluded,args15.base⟩⟩

theorem candidate_limit_lan_nested {base outer : Address} {initial s : State} (entry : Entry initial)
    (cursor : Cursor initial 16 s) (args : Arguments initial s)
    (limit : (policy initial).limitLAN = true)
    (away : ∀ e ∈ lanTrace initial, e.pc ≠ outer) :
    ∃ t, NestedRetires base outer initial.sp (lanTrace initial).length s t ∧
      Cursor initial 21 t ∧ Arguments initial t := by
  let address := stateBase initial + 0x828#64
  have word := policy_lan_word entry cursor.mem
  obtain ⟨loaded, c17⟩ := cursor.loadWordAt (j := 17) entry 9 27 0x828 address rfl (by decide)
    (by rw [args.base]; rfl) word.1 rfl rfl
  let u := writeAt s 9 (s.mem.read64 address) (sitePC initial.pc 17)
  have argsU : Arguments initial u := args.write_scratch 9 _ _ (by decide)
  have test : ((u.readReg .W64 (.gpr 9) == 0#64) != true) = (policy initial).limitLAN := by
    change ((u.readReg64 (.gpr 9) == 0#64) != true) = _
    unfold u
    rw [write_same _ _ _ _ (by decide), ← word.2]
    exact nonzero_test _
  have take := test.trans limit
  obtain ⟨branch, next⟩ := c17.cbnzAt (j := 21) entry .W64 9 16 true rfl take rfl
  have a16 := away ⟨sitePC initial.pc 16,some (address,8),none⟩ (by simp [lanTrace,address])
  have a17 := away (event initial.pc 17) (by simp [lanTrace])
  have r16 := loaded.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr cursor.sp) (Or.inr c17.sp) a16
  have r17 := branch.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c17.sp) (Or.inr next.sp) a17
  refine ⟨_, ?_, next, ⟨argsU.candidate,argsU.bucket,argsU.excluded,argsU.base⟩⟩
  simpa [lanTrace,limit] using r16.append r17

theorem finish_nested {base outer : Address} {initial first : State} (entry : Entry initial)
    (cursor : Cursor initial 66 first)
    (away : ∀ event ∈ finishTrace initial, event.pc ≠ outer) :
    NestedRetires base outer initial.sp (finishTrace initial).length first
      ((returnReady initial (restoreBody initial first 5)).setPC (returnPC initial)) := by
  have restoreAway : ∀ event ∈ restoreTrace initial 5, event.pc ≠ outer := by
    intro event member
    exact away event (by simp [finishTrace,member])
  have restore := fits_restore_nested (base:=base) (outer:=outer) entry cursor 5 (by decide) restoreAway
  have c71 := (popBody entry cursor 5 (by decide)).2
  let mid := restoreBody initial first 5
  let prepared := returnReady initial mid
  have top := stack_topPair entry c71
  have loaded : ImageLoaded initial.pc prepared.mem := by
    have memory : prepared.mem = spilled initial := c71.mem
    rw [memory]
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  have lastStep : (program initial.pc).evalInst instructions[72]! prepared = prepared.setPC (returnPC initial) := by
    change prepared.setPC (prepared.readReg64 .lr) = _
    rfl
  have last := retire_at entry 72 loaded cursor.live rfl lastStep
  have final := last
  have topAway : (sitePC initial.pc 71) ≠ outer :=
    away ⟨sitePC initial.pc 71,some ((stack initial).base,16),none⟩ (by simp [finishTrace])
  have finalAway : (sitePC initial.pc 72) ≠ outer :=
    away ⟨sitePC initial.pc 72,none,none⟩ (by simp [finishTrace])
  have topRun := top.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c71.sp) (Or.inl rfl) topAway
  have finalRun := final.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inl rfl) (Or.inl rfl) finalAway
  have complete := restore.append (topRun.append finalRun)
  simpa [finishTrace,restoreTrace] using complete


theorem accept_nested {base outer : Address} {initial s : State} (entry : Entry initial)
    (cursor : Cursor initial 65 s) (away : ∀ e ∈ acceptTrace initial, e.pc ≠ outer) :
    ∃ t, NestedRetires base outer initial.sp (acceptTrace initial).length s t := by
  obtain ⟨one, next⟩ := cursor.constantAt (j := 66) entry 0 1 rfl (by decide) rfl rfl
  have oneAway : (event initial.pc 65).pc ≠ outer := away (event initial.pc 65) (by simp [acceptTrace])
  have first := one.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr cursor.sp) (Or.inr next.sp) oneAway
  have finishAway : ∀ e ∈ finishTrace initial, e.pc ≠ outer := by
    intro e member
    exact away e (by simp [acceptTrace,member])
  have final := finish_nested (base:=base) entry next finishAway
  exact ⟨_, by simpa [acceptTrace] using first.append final⟩

theorem disabled_completed_nested {base outer : Address} {s t : State} {events : List Access}
    (entry : Entry s) (completed : Completed s t events) (disabled : limitsDisabled s = true)
    (away : ∀ e ∈ events, e.pc ≠ outer) :
    NestedRetires base outer s.sp events.length s t := by
  have checked := checked_return entry completed.1 completed.2
  have traceEq : events = prepareTrace s ++ limitsTrace s ++ acceptTrace s := by
    simpa [callTrace,disabled] using checked.observations
  have prepAway : ∀ e ∈ prepareTrace s, e.pc ≠ outer := by
    intro e member
    apply away e
    rw [traceEq]
    simp [member]
  have limitsAway : ∀ e ∈ limitsTrace s, e.pc ≠ outer := by
    intro e member
    apply away e
    rw [traceEq]
    simp [member]
  have acceptAway : ∀ e ∈ acceptTrace s, e.pc ≠ outer := by
    intro e member
    apply away e
    rw [traceEq]
    simp [member]
  obtain ⟨start,prep,cursor,args⟩ := prepare_nested (base:=base) entry prepAway
  obtain ⟨middle,limits,next,_⟩ := limits_nested (base:=base) entry cursor args limitsAway
  have c65 : Cursor s 65 middle := by simpa [disabled] using next
  obtain ⟨final,accept⟩ := accept_nested (base:=base) entry c65 acceptAway
  have constructed := (prep.append limits).append accept
  have run : NestedRetires base outer s.sp events.length s final := by
    rw [traceEq,List.length_append,List.length_append]
    exact constructed
  have actual := checked.replay.toRetires (base:=base) away
  have same := retires_same_length run.toRetires actual
  rw [← same]
  exact run

namespace LANCall
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

private theorem keep_read {s t : State} (kept : IPLAN.ARM64.kept t = IPLAN.ARM64.kept s)
    (r : BitVec 5) (large : 7 ≤ r.toNat) (not9 : r ≠ 9#5) :
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have reg := congrArg (fun x : State => x.readReg64 (.gpr r)) kept
  have protect : ¬(r.toNat ≤ 6 ∨ r = 9#5) := by
    intro cases
    exact cases.elim (by omega) not9
  simpa only [IPLAN.ARM64.kept, State.readReg64, RegFile.read, protect, if_false] using reg

private theorem lan_frame {s t : State} (kept : IPLAN.ARM64.kept t = IPLAN.ARM64.kept s) :
    CoreFrame s t := by
  have ambientEq := congrArg ARM64.ambient kept
  refine ⟨ambientEq, ?_⟩
  intro i preserved
  have allowed (r : BitVec 5) (h : clobbered r = true) : i ≠ r := by
    intro same
    subst i
    rw [h] at preserved
    contradiction
  apply keep_read kept i _ (allowed 9 rfl)
  apply Nat.le_of_not_gt
  intro small
  have values : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨
      i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 := by omega
  rcases values with eq | eq | eq | eq | eq | eq | eq
  · exact allowed 0 rfl (BitVec.eq_of_toNat_eq eq)
  · exact allowed 1 rfl (BitVec.eq_of_toNat_eq eq)
  · exact allowed 2 rfl (BitVec.eq_of_toNat_eq eq)
  · exact allowed 3 rfl (BitVec.eq_of_toNat_eq eq)
  · exact allowed 4 rfl (BitVec.eq_of_toNat_eq eq)
  · exact allowed 5 rfl (BitVec.eq_of_toNat_eq eq)
  · exact allowed 6 rfl (BitVec.eq_of_toNat_eq eq)


private theorem public_events_of_call (callee : Checked) {s final : State}
    {trace : List IPLAN.ARM64.Observation} (entry : IPLAN.ARM64.Entry s)
    (finished : IPLAN.ARM64.Completed s final trace) :
    publicEvents (publicCall s) = trace.map event := by
  classical
  let view := publicCall s
  have witness : ∃ events, Rep view events := ⟨trace, s, final, rfl, entry, finished⟩
  have chosen := Classical.choose_spec witness
  obtain ⟨other, returned, key, valid, complete⟩ := chosen
  have same : IPLAN.ARM64.PublicEq other s := ⟨congrArg PublicCall.pc key,
    congrArg PublicCall.endpoint key, congrArg PublicCall.family key,
    congrArg (fun k : PublicCall => k.address.first) key,
    congrArg (fun k : PublicCall => k.address.last) key,
    congrArg PublicCall.sp key, congrArg PublicCall.link key⟩
  have equal := (callee.publicTrace other s returned final _ _ valid entry same complete finished).1
  change publicEvents view = _
  unfold publicEvents
  rw [dif_pos witness, equal]


theorem run_nested {base outer : Address} {initial s : State} (callee : Checked) (entry : Entry initial)
    (site : CallSite) (target : site.target initial.pc = lanTarget initial.pc)
    (cursor : Cursor initial site.site s)
    (child : IPLAN.ARM64.Entry (enterCall initial s site))
    (away : ∀ e ∈ ([⟨sitePC initial.pc site.site,none,none⟩] ++ publicEvents (publicCall (enterCall initial s site))), e.pc ≠ outer) :
    ∃ t trace, NestedRetires base outer initial.sp trace.length s t ∧ Cursor initial site.resume t ∧
      t.readReg64 .x0 = IPLAN.reference (IPLAN.ARM64.family (enterCall initial s site))
        (IPLAN.ARM64.address (enterCall initial s site)) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r ≠ 30#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      trace.length ≤ 34 ∧ ChildSafety initial s site trace := by
  let entered := enterCall initial s site
  obtain ⟨t, trace, completed, budget, _, _, _⟩ := callee.termination entered child
  obtain ⟨pc, kept⟩ := callee.abi entered t trace child completed
  obtain ⟨grants, mem⟩ := callee.memorySafety entered t trace child completed
  have entryPC : entered.pc = lanTarget initial.pc := target
  have childReplay := completed.1
  rw [entryPC] at childReplay
  have restoredPC : t.pc = sitePC initial.pc site.resume :=
    pc.trans (write_same s 30 _ _ (by decide))
  have frame : CoreFrame s entered := core_write s 30 _ _ rfl
  have steps : ([(⟨sitePC initial.pc site.site, none, none⟩ : Access)] ++ trace.map event).length ≤ 34 := by
    rw [List.length_append, List.length_map, List.length_singleton]
    omega
  have mapped := public_events_of_call callee child completed
  have childAway : ∀ e ∈ trace, e.pc ≠ outer := by
    intro e member
    have present : event e ∈ publicEvents (publicCall entered) := by
      rw [mapped]
      exact List.mem_map.mpr ⟨e,member,rfl⟩
    exact away (event e) (List.mem_append_right _ present)
  have aSite : sitePC initial.pc site.site ≠ outer :=
    away ⟨sitePC initial.pc site.site,none,none⟩ (by simp)
  have head := (retire_call entry site cursor).singleton_nested (base:=base) (outer:=outer)
    (anchor:=initial.sp) (Or.inr cursor.sp) (Or.inr cursor.sp) aSite
  have body := (lan_stable_retires (base:=base) completed.1 rfl grants childAway).nested
    (anchor:=initial.sp) (Or.inr cursor.sp)
  refine ⟨t, _, ?_,
    ⟨restoredPC, completed.2.2, mem.trans cursor.mem, (congrArg State.sp kept).trans cursor.sp,
      cursor.frame.trans (frame.trans (lan_frame kept))⟩,
    callee.reference entered t trace child completed, ?_, steps, ⟨trace, rfl, grants, (public_events_of_call callee child completed).symm⟩⟩
  · simpa [Nat.add_comm] using head.append body
  · intro r large notLR
    have not9 : r ≠ 9#5 := fun eq => by rw [eq] at large; exact (by decide : ¬19 ≤ (9#5).toNat) large
    exact (keep_read kept r (by omega) not9).trans (write_other s 30 _ _ _ notLR)


end LANCall

namespace PrefixCall
open Discv5.Model.PrefixEqual.ARM64 (Observation Preserves)

private theorem prefix_frame {s t : State} (kept : Preserves s t) : CoreFrame s t := by
  have ambientEq := congrArg ARM64.ambient kept.ambientEq
  refine ⟨ambientEq, ?_⟩
  intro i preserved
  have allowed (r : BitVec 5) (h : clobbered r = true) : i ≠ r := by
    intro same
    subst i
    rw [h] at preserved
    contradiction
  by_cases zero : i = 31#5
  · subst i
    rfl
  · simpa only [State.readReg64, show (i == 31#5) = false from beq_eq_false_iff_ne.mpr zero,
      Bool.false_eq_true, if_false] using kept.registers i
      (allowed 0 rfl) (allowed 1 rfl) (allowed 2 rfl) (allowed 3 rfl)
      (allowed 4 rfl) (allowed 5 rfl) (allowed 6 rfl)


private theorem public_events_of_call (callee : Discv5.Requirements.PrefixEqual.ARM64.Expected)
    {s final : State} {trace : List Observation}
    (entry : Discv5.Requirements.PrefixEqual.ARM64.Entry s)
    (finished : Discv5.Requirements.PrefixEqual.ARM64.Completed s final trace) :
    trace.map event = publicEvents s.pc (Discv5.Requirements.PrefixEqual.ARM64.left s)
      (Discv5.Requirements.PrefixEqual.ARM64.right s) (Discv5.Requirements.PrefixEqual.ARM64.bits s) := by
  obtain ⟨other, run, _, returned, _⟩ := Discv5.Model.PrefixEqual.ARM64.replay s entry.loaded entry.running
    entry.leftReadable entry.rightReadable
  have outcome : Discv5.Requirements.PrefixEqual.ARM64.Completed s other _ := ⟨run, returned⟩
  have same : Discv5.Requirements.PrefixEqual.ARM64.PublicEq s s := ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact congrArg (List.map event) (callee.publicTrace s s final other _ _ entry entry same finished outcome)


theorem run_nested {base outer : Address} {initial s : State}
    (callee : Discv5.Requirements.PrefixEqual.ARM64.Expected) (entry : Entry initial)
    (cursor : Cursor initial 41 s)
    (child : Discv5.Requirements.PrefixEqual.ARM64.Entry (enterCall initial s .subnetPrefix))
    (away : ∀ e ∈ ([⟨sitePC initial.pc 41,none,none⟩] ++
      publicEvents (enterCall initial s .subnetPrefix).pc
        (Discv5.Requirements.PrefixEqual.ARM64.left (enterCall initial s .subnetPrefix))
        (Discv5.Requirements.PrefixEqual.ARM64.right (enterCall initial s .subnetPrefix))
        (Discv5.Requirements.PrefixEqual.ARM64.bits (enterCall initial s .subnetPrefix))), e.pc ≠ outer) :
    ∃ t trace, NestedRetires base outer initial.sp trace.length s t ∧ Cursor initial 42 t ∧
      t.readReg64 .x0 = Discv5.Requirements.PrefixEqual.ARM64.referenceResult
        (enterCall initial s .subnetPrefix) ∧
      (∀ r : BitVec 5, 7 ≤ r.toNat → r ≠ 30#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      trace.length = 1 + Discv5.Requirements.PrefixEqual.ARM64.retirementBudget
        (enterCall initial s .subnetPrefix) ∧ ChildSafety initial s trace := by
  let entered := enterCall initial s .subnetPrefix
  obtain ⟨⟨t, trace, completed, _, budget⟩, _⟩ := callee.termination entered child
  obtain ⟨pc, kept, stack⟩ := callee.abi entered t trace child completed
  obtain ⟨_, childGrants⟩ := callee.memorySafety entered child
  obtain ⟨_, readGrants, fetchGrants⟩ := childGrants t trace completed
  have childReplay : Discv5.Model.PrefixEqual.ARM64.Replay (prefixTarget initial.pc) entered trace t :=
    completed.1
  have head := retire_call entry .subnetPrefix cursor
  have restoredPC : t.pc = sitePC initial.pc 42 :=
    pc.trans (write_same_lr s initial)
  have mem : t.mem = spilled initial := (congrArg State.mem kept.ambientEq).trans cursor.mem
  have live : t.status = .Running := (congrArg State.status kept.ambientEq).trans cursor.live
  have frame : CoreFrame s entered := core_write s 30 _ _ rfl
  have refOutput := callee.reference entered t trace child completed
  have output : t.readReg64 .x0 = Discv5.Requirements.PrefixEqual.ARM64.referenceResult entered :=
    refOutput
  have steps : ([(⟨sitePC initial.pc 41, none, none⟩ : Access)] ++ trace.map event).length =
      1 + Discv5.Requirements.PrefixEqual.ARM64.retirementBudget entered := by
    rw [List.length_append, List.length_map, budget]
    rfl
  have mapped := public_events_of_call callee child completed
  have childAway : ∀ e ∈ trace, e.1 ≠ outer := by
    intro e member
    have present : event e ∈ publicEvents entered.pc (Discv5.Requirements.PrefixEqual.ARM64.left entered)
        (Discv5.Requirements.PrefixEqual.ARM64.right entered) (Discv5.Requirements.PrefixEqual.ARM64.bits entered) := by
      rw [← mapped]
      exact List.mem_map.mpr ⟨e,member,rfl⟩
    exact away (event e) (List.mem_append_right _ present)
  have siteAway : sitePC initial.pc 41 ≠ outer := away ⟨sitePC initial.pc 41,none,none⟩ (by simp)
  have first := head.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr cursor.sp) (Or.inr cursor.sp) siteAway
  have body := (prefix_stable_retires (base:=base) childReplay childAway).nested
    (anchor:=initial.sp) (Or.inr cursor.sp)
  refine ⟨t, _, ?_, ⟨restoredPC, live, mem, stack.trans cursor.sp,
    cursor.frame.trans (frame.trans (prefix_frame kept))⟩, output, ?_, steps, ⟨trace, rfl, fetchGrants, readGrants, mapped⟩⟩
  · simpa [Nat.add_comm] using first.append body
  · intro r large notLR
    have allowed (q : BitVec 5) (small : q.toNat < 7) : r ≠ q := by
      intro eq
      rw [eq] at large
      omega
    by_cases zero : r = 31#5
    · subst r
      rfl
    · have rr : t.readReg64 (.gpr r) = entered.readReg64 (.gpr r) := by
        simpa only [State.readReg64, show (r == 31#5) = false from beq_eq_false_iff_ne.mpr zero,
          Bool.false_eq_true, if_false] using kept.registers r (allowed 0 (by decide))
          (allowed 1 (by decide)) (allowed 2 (by decide)) (allowed 3 (by decide))
          (allowed 4 (by decide)) (allowed 5 (by decide)) (allowed 6 (by decide))
      exact rr.trans (Discv5.Model.NodeCount.ARM64.write_other s 30 _ _ _ notLR)
where
  write_same_lr (s initial : State) :
      Discv5.Requirements.PrefixEqual.ARM64.returnPC (enterCall initial s .subnetPrefix) =
        sitePC initial.pc 42 :=
    Discv5.Model.NodeCount.ARM64.write_same s 30 _ _ (by decide)


end PrefixCall

theorem candidate_nested {base outer : Address} {initial s : State} (callee : LANCall.Checked) (entry : Entry initial)
    (cursor : Cursor initial 16 s) (args : Arguments initial s)
    (away : ∀ e ∈ lanTrace initial, e.pc ≠ outer) :
    ∃ t trace, NestedRetires base outer initial.sp trace.length s t ∧
      Cursor initial (if bypassLAN initial then 65 else 21) t ∧ Arguments initial t ∧
      trace.length ≤ 38 ∧ TraceGranted initial trace ∧ trace = lanTrace initial := by
  let address := stateBase initial + 0x828#64
  have read : ReadGrant initial address 8 := by
    have eq : (policyLoan initial).base + BitVec.ofNat 64 32 = address := by
      change stateBase initial + 0x808#64 + 32#64 = address
      rw [BitVec.add_assoc]
      rfl
    exact eq ▸ grant_policy (off := 32) (width := 8) entry (by decide)
  have readSafe := TraceGranted.one (caller_read_granted entry 16 read)
  have branchSafe := TraceGranted.one (plain_granted entry 17)
  have word := policy_lan_word entry cursor.mem
  obtain ⟨loaded, c17⟩ := cursor.loadWordAt (j := 17) entry 9 27 0x828 address rfl (by decide)
    (by rw [args.base]; rfl) word.1 rfl rfl
  let u := writeAt s 9 (s.mem.read64 address) (sitePC initial.pc 17)
  have argsU : Arguments initial u := args.write_scratch 9 _ _ (by decide)
  have a16 := away ⟨sitePC initial.pc 16,some (address,8),none⟩ (by simp [lanTrace,address])
  have a17 := away (event initial.pc 17) (by simp [lanTrace])
  have r16 := loaded.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr cursor.sp) (Or.inr c17.sp) a16
  have test : ((u.readReg .W64 (.gpr 9) == 0#64) != true) = (policy initial).limitLAN := by
    change ((u.readReg64 (.gpr 9) == 0#64) != true) = _
    unfold u
    rw [write_same _ _ _ _ (by decide), ← word.2]
    exact nonzero_test _
  cases countLAN : (policy initial).limitLAN with
  | true =>
    have take := test.trans countLAN
    obtain ⟨branch, next⟩ := c17.cbnzAt (j := 21) entry .W64 9 16 true rfl take rfl
    have r17 := branch.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c17.sp) (Or.inr next.sp) a17
    have expected : bypassLAN initial = false := by simp [bypassLAN, countLAN]
    rw [expected]
    refine ⟨_, [⟨sitePC initial.pc 16,some (address,8),none⟩,event initial.pc 17], ?_, next, ⟨argsU.candidate, argsU.bucket, argsU.excluded, argsU.base⟩, by change 2 ≤ 38; decide, readSafe.append branchSafe, ?_⟩
    · simpa using r16.append r17
    · simp [lanTrace, countLAN, address, event]
  | false =>
    have take := test.trans countLAN
    obtain ⟨branch, c18⟩ := c17.cbnzAt (j := 18) entry .W64 9 16 false rfl take rfl
    have r17 := branch.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c17.sp) (Or.inr c18.sp) a17
    obtain ⟨arg, c19⟩ := c18.moveAt (j := 19) entry 0 19 rfl (by decide) rfl rfl
    have a18 := away (event initial.pc 18) (by simp [lanTrace,countLAN])
    have r18 := arg.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c18.sp) (Or.inr c19.sp) a18
    let p := candidateBase initial
    let moved := writeAt (u.setPC (sitePC initial.pc 18)) 0 (u.readReg64 (.gpr 19)) (sitePC initial.pc 19)
    have argP : moved.readReg64 .x0 = p := (write_same _ _ _ _ (by decide)).trans argsU.candidate
    have grant : (spilled initial).canRead (p + 8) 24 = true := by
      have rValid := (loan_valid entry).2.1
      have all := spill_read entry rValid (entry.separateFrame (candidateLoan initial) (by simp))
        entry.candidateRead (off := 0) (width := 24) (by change 0 + 24 ≤ 24; decide)
      simpa [candidateLoan, p] using all
    have family : (spilled initial).read64 (p + 8) = 4 ∨ (spilled initial).read64 (p + 8) = 6 := by
      have same := congrArg Endpoint.family (candidate_spill entry)
      change (spilled initial).read64 (p + 8) = (candidate initial).family at same
      rw [same]
      exact entry.candidateFamily
    have child := LANCall.enter entry .candidateLAN rfl c19 p argP entry.candidateValid grant family
    have entered : IPLAN.ARM64.endpoint (enterCall initial moved .candidateLAN) = p := by
      unfold IPLAN.ARM64.endpoint enterCall
      exact (Discv5.Model.NodeCount.ARM64.write_other _ _ _ _ _ (by decide)).trans argP
    have view : LANCall.publicCall (enterCall initial moved .candidateLAN) =
        ⟨lanTarget initial.pc, p, (candidate initial).family, (candidate initial).address,
          (stack initial).base, sitePC initial.pc 20⟩ := by
      have endpointEq := candidate_spill entry
      have mem : (enterCall initial moved .candidateLAN).mem = spilled initial := c19.mem
      have sp : (enterCall initial moved .candidateLAN).sp = (stack initial).base := c19.sp
      have link : IPLAN.ARM64.link (enterCall initial moved .candidateLAN) = sitePC initial.pc 20 :=
        write_same _ _ _ _ (by decide)
      unfold LANCall.publicCall IPLAN.ARM64.family IPLAN.ARM64.address
      rw [entered, mem, sp, link]
      exact congrArg (fun endpoint : Endpoint =>
        LANCall.PublicCall.mk (lanTarget initial.pc) p endpoint.family endpoint.address (stack initial).base
          (sitePC initial.pc 20)) endpointEq
    have lanAway : ∀ e ∈ ([⟨sitePC initial.pc 19,none,none⟩] ++
        LANCall.publicEvents (LANCall.publicCall (enterCall initial moved .candidateLAN))), e.pc ≠ outer := by
      intro e member
      apply away e
      rw [view] at member
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with same | member
      · subst e
        simp [lanTrace,countLAN,event,p]
      · simp [lanTrace,countLAN,p,member]
    obtain ⟨v, events, ran, c20, value, kept, bound, safety⟩ :=
      LANCall.run_nested (base:=base) callee entry .candidateLAN rfl c19 child lanAway
    have resultEq : v.readReg64 .x0 = IPLAN.reference (candidate initial).family (candidate initial).address := by
      have raw : v.readReg64 .x0 = IPLAN.reference (IPLAN.ARM64.family (enterCall initial moved .candidateLAN))
        (IPLAN.ARM64.address (enterCall initial moved .candidateLAN)) := value
      rw [raw]
      have mem : (enterCall initial moved .candidateLAN).mem = spilled initial := c19.mem
      have same := candidate_spill entry
      change (⟨(spilled initial).read64 (p + 8), IPLAN.ARM64.addressBytes (spilled initial) p⟩ : Endpoint) =
        candidate initial at same
      unfold IPLAN.ARM64.family IPLAN.ARM64.address
      rw [mem, entered]
      exact congrArg (fun ep : Endpoint => IPLAN.reference ep.family ep.address) same
    have out : (v.readReg64 .x0 != 0) = bypassLAN initial := by
      rw [resultEq]
      unfold bypassLAN Endpoint.isLAN
      rw [countLAN]
      unfold IPLAN.reference
      split <;> split <;> decide
    have tested : ((v.readReg .W64 .x0 == 0#64) != true) = bypassLAN initial := by
      change ((v.readReg64 .x0 == 0#64) != true) = _
      rw [← out]
      exact nonzero_test _
    have target : BitVec.ofNat 64 (4 * (20 : Site).val) + (if bypassLAN initial then 180#64 else 4#64) =
      BitVec.ofNat 64 (4 * (if bypassLAN initial then (65 : Site) else 21).val) := by
      cases bypassLAN initial <;> rfl
    obtain ⟨next, ending⟩ := c20.cbnzAt entry .W64 0 180 (bypassLAN initial) rfl tested target
    have a20 := away (event initial.pc 20) (by simp [lanTrace,countLAN])
    have r20 := next.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
      (Or.inr c20.sp) (Or.inr ending.sp) a20
    have finishedArgs : Arguments initial (v.setPC (sitePC initial.pc (if bypassLAN initial then 65 else 21))) := by
      exact ⟨(kept 19 (by decide) (by decide)).trans argsU.candidate,
        (kept 20 (by decide) (by decide)).trans argsU.bucket,
        (kept 21 (by decide) (by decide)).trans argsU.excluded,
        (kept 27 (by decide) (by decide)).trans argsU.base⟩
    refine ⟨_, [⟨sitePC initial.pc 16,some (address,8),none⟩] ++ [event initial.pc 17] ++
      [event initial.pc 18] ++ events ++ [event initial.pc 20], ?_, ending, finishedArgs, ?_,
      readSafe.append (branchSafe.append ((TraceGranted.one (plain_granted entry 18)).append
        ((LANCall.candidate_trace_granted entry c19 argP safety).append
          (TraceGranted.one (plain_granted entry 20))))), ?_⟩
    · simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        r16.append (r17.append (r18.append (ran.append r20)))
    · simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append, List.length_nil]
      omega
    · obtain ⟨childTrace, traceEq, _, viewEq⟩ := safety
      change _ = LANCall.publicEvents (LANCall.publicCall (enterCall initial moved .candidateLAN)) at viewEq
      rw [view] at viewEq
      simp [lanTrace, countLAN, traceEq, viewEq, event, address, p, CallSite.site, CallSite.resume]


theorem bypass_completed_nested {base outer : Address} {s t : State} {events : List Access}
    (entry : Entry s) (completed : Completed s t events) (disabled : limitsDisabled s = false)
    (bypass : bypassLAN s = true) (away : ∀ e ∈ events, e.pc ≠ outer) :
    NestedRetires base outer s.sp events.length s t := by
  have checked := checked_return entry completed.1 completed.2
  have traceEq : events = prepareTrace s ++ limitsTrace s ++ lanTrace s ++ acceptTrace s := by
    simpa [callTrace,disabled,bypass,List.append_assoc] using checked.observations
  have prepAway : ∀ e ∈ prepareTrace s, e.pc ≠ outer := by
    intro e member
    apply away e
    rw [traceEq]
    simp [member]
  have limitsAway : ∀ e ∈ limitsTrace s, e.pc ≠ outer := by
    intro e member
    apply away e
    rw [traceEq]
    simp [member]
  have lanAway : ∀ e ∈ lanTrace s, e.pc ≠ outer := by
    intro e member
    apply away e
    rw [traceEq]
    simp [member]
  have acceptAway : ∀ e ∈ acceptTrace s, e.pc ≠ outer := by
    intro e member
    apply away e
    rw [traceEq]
    simp [member]
  obtain ⟨start,prep,cursor,args⟩ := prepare_nested (base:=base) entry prepAway
  obtain ⟨middle,limits,next,argsNext⟩ := limits_nested (base:=base) entry cursor args limitsAway
  have c16 : Cursor s 16 middle := by simpa [disabled] using next
  obtain ⟨after,trace,lan,cand,_,_,_,observed⟩ := candidate_nested (base:=base)
    _root_.ARM64.discv5_ip_lan.equal entry c16 argsNext lanAway
  have c65 : Cursor s 65 after := by simpa [bypass] using cand
  obtain ⟨final,accept⟩ := accept_nested (base:=base) entry c65 acceptAway
  rw [observed] at lan
  have constructed := ((prep.append limits).append lan).append accept
  have run : NestedRetires base outer s.sp events.length s final := by
    rw [traceEq,List.length_append,List.length_append,List.length_append]
    exact constructed
  have actual := checked.replay.toRetires (base:=base) away
  have same := retires_same_length run.toRetires actual
  rw [← same]
  exact run

theorem start_nested {base outer : Address} {initial s : State} (entry : Entry initial)
    (cursor : Cursor initial 26 s) (args : Arguments initial s)
    (bits : (s.readReg64 (.gpr 26)).toNat = (policy initial).prefix (candidate initial))
    (away : ∀ e ∈ startTrace initial, e.pc ≠ outer) :
    ∃ t, NestedRetires base outer initial.sp (startTrace initial).length s t ∧ Cursor initial 30 t ∧
      LoopArgs initial t 0 (0,0) := by
  obtain ⟨ptr, c27⟩ := cursor.addAt (j := 27) entry 22 27 0x830 rfl (by decide) rfl rfl
  let u := writeAt s 22 (s.readReg64 (.gpr 27) + 0x830#64) (sitePC initial.pc 27)
  obtain ⟨count, c28⟩ := c27.constantAt (j := 28) entry 23 442 rfl (by decide) rfl rfl
  let v := writeAt u 23 442 (sitePC initial.pc 28)
  obtain ⟨a, c29⟩ := c28.constantAt (j := 29) entry 24 0 rfl (by decide) rfl rfl
  let w := writeAt v 24 0 (sitePC initial.pc 29)
  obtain ⟨b, c30⟩ := c29.constantAt (j := 30) entry 25 0 rfl (by decide) rfl rfl
  let t := writeAt w 25 0 (sitePC initial.pc 30)
  have argsU : Arguments initial u := args.write_other 22 _ _ (by decide) (by decide) (by decide) (by decide)
  have argsV : Arguments initial v := argsU.write_other 23 _ _ (by decide) (by decide) (by decide) (by decide)
  have argsW : Arguments initial w := argsV.write_other 24 _ _ (by decide) (by decide) (by decide) (by decide)
  have argsT : Arguments initial t := argsW.write_other 25 _ _ (by decide) (by decide) (by decide) (by decide)
  have a26 := away (event initial.pc 26) (by simp [startTrace])
  have a27 := away (event initial.pc 27) (by simp [startTrace])
  have a28 := away (event initial.pc 28) (by simp [startTrace])
  have a29 := away (event initial.pc 29) (by simp [startTrace])
  have r26 := ptr.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr cursor.sp) (Or.inr c27.sp) a26
  have r27 := count.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c27.sp) (Or.inr c28.sp) a27
  have r28 := a.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c28.sp) (Or.inr c29.sp) a28
  have r29 := b.singleton_nested (base:=base) (outer:=outer) (anchor:=initial.sp)
    (Or.inr c29.sp) (Or.inr c30.sp) a29
  refine ⟨t, r26.append (r27.append (r28.append r29)), c30, ⟨argsT, ?_, rfl,rfl,rfl,bits⟩⟩
  change s.readReg64 (.gpr 27) + 0x830#64 = slotBase initial 0
  rw [args.base]
  simp [slotBase,tableBase]


end Discv5.IPFits.ARM64
