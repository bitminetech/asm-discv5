import Proofs.Discv5NodeAddARM64PeerPatch

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- Every actual prefix inside any linked child stays in the child's entry
stack pointer or its 96-byte frame. -/
theorem child_prefix_sp {base outer : Address} {s t u : State} {kind : Child}
    {events : List (Observation kind)} {n : Nat}
    (children : CheckedChildren) (ready : ChildEntry s kind)
    (completed : ChildCompleted s t kind events)
    (away : ∀ event ∈ events, childEventPC kind event ≠ outer)
    (segment : RetiresUntil (program base) (fun st => st.pc = outer) n s u)
    (bound : n ≤ events.length) : NestedSP s.sp u := by
  cases kind with
  | endpoint =>
    have whole := endpoint_stable_retires (base:=base) completed.1
      ((children.endpoint.effects s t events ready completed).2) away
    exact Or.inl (whole.prefix_sp segment bound)
  | equal =>
    have whole := equal_stable_retires (base:=base) completed.1 away
    exact Or.inl (whole.prefix_sp segment bound)
  | find =>
    exact (Discv5.NodeFind.ARM64.completed_nested_retires (base:=base) ready completed away).prefix_sp segment bound
  | fits =>
    exact (Discv5.IPFits.ARM64.completed_nested_retires (base:=base) ready completed away).prefix_sp segment bound
  | bucket =>
    exact (Discv5.Bucket.ARM64.completed_nested_retires (base:=base) ready completed away).prefix_sp segment bound
  | count =>
    have whole := count_stable_retires (base:=base) completed.1 away
    exact Or.inl (whole.prefix_sp segment bound)
  | zero =>
    have whole := zero_stable_retires (base:=base) completed.1
      ((children.zero.effects s t events ready completed).2) away
    exact Or.inl (whole.prefix_sp segment bound)
  | copy =>
    have whole := copy_stable_retires (base:=base) completed.1
      ((children.copy.effects s t events ready completed).2) away
    exact Or.inl (whole.prefix_sp segment bound)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def WrapperSPStable : Instr → Bool
  | .stp .W64 _ _ (.Offset .sp _) => true
  | .ldp .W64 false (.gpr _) (.gpr _) (.Offset .sp _) => true
  | .ldr _ _ _ (.gpr _) (.Offset (.gpr _) _) => true
  | .str _ _ (.Offset (.gpr _) _) => true
  | .addSubImm _ _ (.gpr _) _ _ _ | .addSubImm _ _ .xzr _ _ _ => true
  | .addSubShift _ _ (.gpr _) _ _ _ _ | .addSubShift _ _ .xzr _ _ _ _ => true
  | .logicalShift _ _ (.gpr _) _ _ _ _ | .moveWide _ _ (.gpr _) _ _ => true
  | .cbz .. | .bCond .. | .b .. | .bl .. | .ret .. => true
  | _ => false

theorem wrapper_stable_images :
    (List.range 111).all (fun i => if i = 0 ∨ i = 109 then true else WrapperSPStable instructions[i]!) = true := by
  decide +kernel

theorem wrapper_stable_instruction (base : Address) (s : State) (i : Instr)
    (valid : WrapperSPStable i = true) : ((program base).evalInst i s).sp = s.sp := by
  cases i <;> simp only [WrapperSPStable] at valid <;> try contradiction
  all_goals simp only [Program.evalInst,execInstWithSvc]
  all_goals try simp only [execAddSubImm,execAddSubShift,execLogicalShift,execMoveWide]
  all_goals try simp only [State.writeReg,State.writeReg64,State.advancePC,State.setPC,State.setPState]
  all_goals repeat' split at * <;> simp_all [State.writeReg,State.writeReg64,State.advancePC,State.setPC,State.setPState,
    execLdr,execStr,execLdp,execStp,checkAddrSPAligned,checkRegSPAligned,evalAddrMode,AddrMode.baseReg,State.setStatus,State.setMem]
  all_goals simp only [apply_ite]
  all_goals repeat' split <;> simp_all

theorem child_return_sp {s t : State} {kind : Child} {events : List (Observation kind)}
    (children : CheckedChildren) (ready : ChildEntry s kind)
    (completed : ChildCompleted s t kind events) : t.sp = s.sp := by
  cases kind with
  | endpoint => simpa [Discv5.ENREndpoint.ARM64.kept] using congrArg State.sp ((children.endpoint.abi s t events ready completed).1)
  | equal => exact (children.equal.abi s t events ready completed).2.2
  | find => exact (children.find.abi s t events ready completed).2.1
  | fits => exact (children.fits.abi s t events ready completed).2.1
  | bucket => exact (children.bucket.abi s t events ready completed).2.1
  | count => exact (children.count.abi s t events ready completed).2.2
  | zero => simpa [Discv5.Zero.ARM64.kept] using congrArg State.sp ((children.zero.abi s t events ready completed).2)
  | copy => simpa [Discv5.Copy.ARM64.kept] using congrArg State.sp ((children.copy.abi s t events ready completed).2)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- Every ordinary wrapper instruction preserves the current stack pointer. -/
theorem wrapper_site_sp {base : Address} (v : State) (site : Site)
    (notFirst : site.val ≠ 0) (notRestore : site.val ≠ 109) :
    ((program base).evalInst instructions[site.val]! v).sp = v.sp := by
  have checked := List.all_eq_true.mp wrapper_stable_images site.val (List.mem_range.mpr site.isLt)
  simp only [notFirst, notRestore, or_self, if_false] at checked
  exact wrapper_stable_instruction base v _ checked

/-- While a linked child executes, its stack pointer stays inside the caller's
reserved frame, including the nested 96-byte child area. -/
theorem child_prefix_in_frame {base outer : Address} {initial s t u : State} {kind : Child}
    {events : List (Observation kind)} {n : Nat}
    (children : CheckedChildren) (ready : ChildEntry s kind)
    (completed : ChildCompleted s t kind events)
    (away : ∀ event ∈ events, childEventPC kind event ≠ outer)
    (segment : RetiresUntil (program base) (fun st => st.pc = outer) n s u)
    (bound : n ≤ events.length) (atFrame : s.sp = privateSP initial) :
    u.sp = privateSP initial ∨ u.sp = (stack initial).base := by
  have within := child_prefix_sp children ready completed away segment bound
  rcases within with same | nested
  · exact Or.inl (same.trans atFrame)
  · right
    rw [nested, ← child_stack_base atFrame]

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

set_option linter.unusedSimpArgs false

/-- A successfully retired epilogue pair restores the wrapper's 128-byte frame. -/

theorem wrapper_restore_sp (base : Address) (v : State)
    (live : ((program base).evalInst instructions[109]! v).status = .Running) :
    ((program base).evalInst instructions[109]! v).sp = v.sp + 128#64 := by
  have effect : (program base).evalInst instructions[109]! v =
      (if !v.spAligned then v.setStatus (.Exception "SP alignment fault") else
        if !(v.mem.canRead v.sp 8 && v.mem.canRead (v.sp+8#64) 8) then
          v.setStatus (.Exception "permission fault") else
          (((v.writeReg64 .sp (v.sp+128#64)).writeReg64 (.gpr 29)
            (v.mem.read64 v.sp)).writeReg64 .lr (v.mem.read64 (v.sp+8#64))).advancePC) := by
    rfl
  rw [effect] at live ⊢
  by_cases aligned : v.spAligned = true
  · simp only [aligned, Bool.not_true, Bool.false_eq_true, if_false] at live ⊢
    by_cases readable : (v.mem.canRead v.sp 8 && v.mem.canRead (v.sp+8#64) 8) = true
    · simp [readable, State.writeReg64, State.advancePC, State.setPC]
    · have no : (v.mem.canRead v.sp 8 && v.mem.canRead (v.sp+8#64) 8) = false := Bool.eq_false_iff.mpr readable
      simp [no, State.setStatus] at live
  · have no : v.spAligned = false := Bool.eq_false_iff.mpr aligned
    simp [no, State.setStatus] at live

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- Every linked call preserves the wrapper SP on entry and on return. -/
theorem linked_call_sp {base : Address} {v w : State} {site : Site} {kind : Child}
    {events : List (Observation kind)} (children : CheckedChildren)
    (binding : childAt site = some kind)
    (ready : ChildEntry ((program base).evalInst instructions[site.val]! v) kind)
    (completed : ChildCompleted ((program base).evalInst instructions[site.val]! v) w kind events) :
    ((program base).evalInst instructions[site.val]! v).sp = v.sp ∧ w.sp = v.sp := by
  have sites : ∀ site : Site, ∀ kind : Child, childAt site = some kind →
      site.val ≠ 0 ∧ site.val ≠ 109 := by decide +kernel
  have bounds := sites site kind binding
  have entrySP := wrapper_site_sp (base:=base) v site bounds.1 bounds.2
  exact ⟨entrySP,(child_return_sp children ready completed).trans entrySP⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- An actual retirement sequence annotated with an invariant at every boundary. -/
inductive InvariantRetires (base stop : Address) (invariant : State → Prop) : Nat → State → State → Prop where
  | done (s : State) (within : invariant s) : InvariantRetires base stop invariant 0 s s
  | next {n : Nat} {s u t : State} (away : s.pc ≠ stop)
      (step : Step (program base) s u) (within : invariant s)
      (tail : InvariantRetires base stop invariant n u t) :
      InvariantRetires base stop invariant (n+1) s t

theorem InvariantRetires.append {base stop : Address} {inv : State → Prop}
    {n m : Nat} {s u t : State} (head : InvariantRetires base stop inv n s u)
    (tail : InvariantRetires base stop inv m u t) : InvariantRetires base stop inv (n+m) s t := by
  induction head with
  | done => simpa using tail
  | next away step within _ ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using InvariantRetires.next away step within (ih tail)

theorem RetiresUntil.with_invariant {base stop : Address} {inv : State → Prop} {n : Nat} {s t : State}
    (run : RetiresUntil (program base) (fun st => st.pc = stop) n s t)
    (every : ∀ k u, RetiresUntil (program base) (fun st => st.pc = stop) k s u → k ≤ n → inv u) :
    InvariantRetires base stop inv n s t := by
  induction run with
  | done => exact .done _ (every 0 _ (.done _) (by omega))
  | @next n s u t away step tail ih =>
    refine .next away step (every 0 s (.done s) (by omega)) (ih ?_)
    intro k v part bound
    exact every (k+1) v (.next away step part) (by omega)

theorem InvariantRetires.prefix_invariant {base stop : Address} {inv : State → Prop}
    {n total : Nat} {s u t : State} (whole : InvariantRetires base stop inv total s t)
    (segment : RetiresUntil (program base) (fun st => st.pc = stop) n s u) (bound : n ≤ total) : inv u := by
  induction whole generalizing n u with
  | done state within =>
    have : n = 0 := by omega
    subst n
    cases segment
    exact within
  | @next k current middle final away step within rest ih =>
    cases segment with
    | done => exact within
    | @next j current next u inside step' more =>
      cases step_unique base step step'
      exact ih more (by omega)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def FrameSP (initial current : State) : Prop :=
  current.sp = initial.sp ∨ current.sp = privateSP initial ∨ current.sp = (stack initial).base

/-- Every native retirement in a linked child respects the parent frame. -/
theorem child_frame_retires {base outer : Address} {initial s t : State} {kind : Child}
    {events : List (Observation kind)} (children : CheckedChildren)
    (ready : ChildEntry s kind) (completed : ChildCompleted s t kind events)
    (away : ∀ event ∈ events, childEventPC kind event ≠ outer)
    (atFrame : s.sp = privateSP initial) :
    InvariantRetires base outer (FrameSP initial) events.length s t := by
  apply (child_retires (base:=base) children ready completed away).with_invariant
  intro k u part bound
  have within := child_prefix_in_frame children ready completed away part bound atFrame
  exact Or.inr within

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

theorem wrapper_push_sp {s : State} (entry : Entry s enr) :
    ((program s.pc).evalInst instructions[0]! s).sp = privateSP s := by
  have aligns := Discv5.Bucket.ARM64.sp_aligned entry.stackAlign
  have left : s.mem.canWrite (privateSP s) 8 = true := by
    simpa using local_grant entry 0 8 (by decide)
  have right := local_grant entry 8 8 (by decide)
  have effect : (program s.pc).evalInst instructions[0]! s = firstPush s := by
    change (if !s.spAligned then _ else _) = _
    rw [aligns]
    change (if !(s.mem.canWrite (s.sp+(-128#64)) 8 && s.mem.canWrite (s.sp+(-128#64)+8) 8)
      then _ else _) = _
    rw [← BitVec.sub_eq_add_neg]
    change (if !(s.mem.canWrite (privateSP s) 8 && s.mem.canWrite (privateSP s+BitVec.ofNat 64 8) 8)
      then _ else _) = _
    rw [left,right]
    simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
    rw [show s.readReg64 .sp = s.sp from rfl]
    change ((Discv5.Bucket.ARM64.savePair s (s.sp+(-128#64)) (.gpr 29) .lr).writeReg64 .sp (s.sp+(-128#64))).advancePC = _
    rw [← BitVec.sub_eq_add_neg]
    rfl
  rw [effect]
  rfl

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

theorem RetiresUntil.one_with_invariant {base stop : Address} {inv : State → Prop} {s t : State}
    (run : RetiresUntil (program base) (fun st => st.pc = stop) 1 s t)
    (before : inv s) (after : inv t) : InvariantRetires base stop inv 1 s t := by
  cases run with
  | next away step rest =>
    cases rest
    exact .next away step before (.done _ after)

theorem wrapper_single_frame {initial s t : State} {event : Event}
    (entry : Entry initial enr) (children : CheckedChildren)
    (run : Replay initial.pc (continuation initial) s [event] t)
    (before : FrameSP initial s) (after : FrameSP initial t) :
    InvariantRetires initial.pc (continuation initial) (FrameSP initial) 1 s t := by
  have native := run.nativeRetires children (run.events_away entry children)
  exact native.one_with_invariant before after

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

theorem replay_caller_fetch {initial v t : State} {site : Site} {events : List Event}
    (entry : Entry initial enr) (run : Replay initial.pc (continuation initial) v events t)
    (here : v.pc = sitePC initial.pc site) (returned : t.pc = continuation initial) :
    v.status = .Running ∧ v.pc ≠ continuation initial ∧
      (program initial.pc).fetchMem v.mem v.pc = some instructions[site.val]! := by
  cases run with
  | done =>
    exfalso
    apply entry.returnOutside (callerCode initial) (by simp [codeRegions])
    rw [← returned,here]
    exact caller_inside entry site
  | @next current final tail other live inside pc fetch rest =>
    have same := sitePC_injective entry (pc.symm.trans here)
    subst other
    exact ⟨live,inside,fetch⟩
  | child other bound pc link ready native rest =>
    exact (child_not_caller entry _ site (pc.symm.trans here)).elim

/-- A wrapper call and all of its linked retirements stay in the parent frame. -/
theorem linked_call_frame_retires {initial v w : State} {site : Site} {kind : Child}
    {observed : List (Observation kind)} (entry : Entry initial enr) (children : CheckedChildren)
    (here : v.pc = sitePC initial.pc site) (binding : childAt site = some kind)
    {t : State} {allEvents : List Event}
    (full : Replay initial.pc (continuation initial) v allEvents t)
    (returned : t.pc = continuation initial)
    (step : Replay initial.pc (continuation initial) v
      (.caller (observe v instructions[site.val]!) :: observed.map (Event.child kind)) w)
    (ready : ChildEntry ((program initial.pc).evalInst instructions[site.val]! v) kind)
    (completed : ChildCompleted ((program initial.pc).evalInst instructions[site.val]! v) w kind observed)
    (atFrame : v.sp = privateSP initial) :
    InvariantRetires initial.pc (continuation initial) (FrameSP initial) (observed.length+1) v w := by
  have away : ∀ event ∈ observed, childEventPC kind event ≠ continuation initial := by
    intro event member
    exact step.events_away entry children (.child kind event) (by simp [member])
  have entrySP := (linked_call_sp children binding ready completed).1.trans atFrame
  have child := child_frame_retires (base:=initial.pc) children ready completed away entrySP
  obtain ⟨live,inside,fetch⟩ := replay_caller_fetch entry full here returned
  exact .next inside (.exec live fetch) (Or.inr (Or.inl atFrame)) child

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

theorem wrapper_edges_before_restore :
    ∀ (site next : Site), site.val < 109 → next.val ∈ wrapperEdges site.val → next.val ≤ 109 := by
  decide +kernel

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- The actual wrapper body reaches the restore with its private SP intact,
while every retirement in the body stays within the reserved frame. -/
theorem completed_body_frame {initial t : State}
    (entry : Entry initial enr) (children : CheckedChildren)
    (returned : t.pc = continuation initial) (live : t.status = .Running) :
    ∀ (site : Site) {v : State} {events : List Event},
      0 < site.val → site.val ≤ 109 → v.pc = sitePC initial.pc site →
      v.sp = privateSP initial → Replay initial.pc (continuation initial) v events t →
      ∃ (atRestore : State) (head tail : List Event), events = head ++ tail ∧
        Replay initial.pc (continuation initial) v head atRestore ∧
        atRestore.pc = sitePC initial.pc 109 ∧ atRestore.sp = privateSP initial ∧
        Replay initial.pc (continuation initial) atRestore tail t ∧
        InvariantRetires initial.pc (continuation initial) (FrameSP initial) head.length v atRestore := by
  have go : ∀ n : Nat, ∀ (site : Site) {v : State} {events : List Event},
      109-site.val ≤ n → 0 < site.val → site.val ≤ 109 → v.pc = sitePC initial.pc site →
      v.sp = privateSP initial → Replay initial.pc (continuation initial) v events t →
      ∃ (atRestore : State) (head tail : List Event), events = head ++ tail ∧
        Replay initial.pc (continuation initial) v head atRestore ∧
        atRestore.pc = sitePC initial.pc 109 ∧ atRestore.sp = privateSP initial ∧
        Replay initial.pc (continuation initial) atRestore tail t ∧
        InvariantRetires initial.pc (continuation initial) (FrameSP initial) head.length v atRestore := by
    intro n
    induction n with
    | zero =>
      intro site v events measure positive upper here sp run
      have same : site = 109 := Fin.ext (by omega)
      subst site
      exact ⟨v,[],events,by simp,.done _,here,sp,run,.done _ (Or.inr (Or.inl sp))⟩
    | succ n ih =>
      intro site v events measure positive upper here sp run
      by_cases restore : site.val = 109
      · have same : site = 109 := Fin.ext restore
        subst site
        exact ⟨v,[],events,by simp,.done _,here,sp,run,.done _ (Or.inr (Or.inl sp))⟩
      · have below : site.val < 109 := by omega
        have nonreturn : site.val ≠ 110 := by omega
        cases binding : childAt site with
        | none =>
          obtain ⟨next,tail,edge,target,step,eventsEq,rest⟩ :=
            completed_noncall_step entry run returned live here binding nonreturn
          have forward := wrapper_edge_increases site.val next.val site.isLt edge
          have nextUpper := wrapper_edges_before_restore site next below edge
          have nextSP : ((program initial.pc).evalInst instructions[site.val]! v).sp = privateSP initial :=
            (wrapper_site_sp (base:=initial.pc) v site (by omega) (by omega)).trans sp
          obtain ⟨finish,head,last,eq,headRun,finishPC,finishSP,lastRun,framed⟩ :=
            ih next (by omega) (by omega) nextUpper target nextSP rest
          refine ⟨finish,.caller (observe v instructions[site.val]!) :: head,last,?_,step.append headRun,
            finishPC,finishSP,lastRun,?_⟩
          · simp only [eventsEq,eq,List.cons_append]
          · have one := wrapper_single_frame entry children step (Or.inr (Or.inl sp)) (Or.inr (Or.inl nextSP))
            simpa [Nat.add_comm] using one.append framed
        | some kind =>
          obtain ⟨w,observed,tail,eventsEq,step,ready,native,rest⟩ :=
            completed_call_step entry run returned here binding
          have linked := native_call_enters_linked_child here binding
          obtain ⟨next,_,edge,target⟩ := callsite_return_successor binding linked.2 native
          have forward := wrapper_edge_increases site.val next.val site.isLt edge
          have nextUpper := wrapper_edges_before_restore site next below edge
          have nextSP : w.sp = privateSP initial := (linked_call_sp children binding ready native).2.trans sp
          obtain ⟨finish,head,last,eq,headRun,finishPC,finishSP,lastRun,framed⟩ :=
            ih next (by omega) (by omega) nextUpper target nextSP rest
          refine ⟨finish,(.caller (observe v instructions[site.val]!) :: observed.map (Event.child kind)) ++ head,
            last,?_,step.append headRun,finishPC,finishSP,lastRun,?_⟩
          · simp only [eventsEq,eq,List.cons_append,List.append_assoc]
          · have called := linked_call_frame_retires entry children here binding run returned step ready native sp
            simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using called.append framed
  intro site v events positive upper here sp run
  exact go (109-site.val) site (Nat.le_refl _) positive upper here sp run

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- The native execution, from entry through the last wrapper restore, has
an actual retirement trace entirely within the reserved stack frame. -/
theorem completed_through_restore_frame {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events) :
    ∃ (atRestore : State) (head tail : List Event), events = head ++ tail ∧
      Replay s.pc (continuation s) s head atRestore ∧
      atRestore.pc = sitePC s.pc 109 ∧ atRestore.sp = privateSP s ∧
      Replay s.pc (continuation s) atRestore tail t ∧
      InvariantRetires s.pc (continuation s) (FrameSP s) head.length s atRestore := by
  have here : s.pc = sitePC s.pc 0 := by simp [sitePC]
  obtain ⟨next,tail,edge,target,step,eq,rest⟩ :=
    completed_noncall_step entry complete.1 complete.2.1 complete.2.2 here (by decide) (by decide)
  have nextOne : next = 1 := by
    have only : ∀ i : Site, i.val ∈ wrapperEdges 0 → i = 1 := by decide +kernel
    exact only next edge
  subst next
  have sp := wrapper_push_sp entry
  obtain ⟨finish,head,last,split,headRun,finishPC,finishSP,lastRun,framed⟩ :=
    completed_body_frame entry children complete.2.1 complete.2.2 1 (by decide) (by decide) target sp rest
  refine ⟨finish,.caller (observe s instructions[0]!) :: head,last,?_,step.append headRun,
    finishPC,finishSP,lastRun,?_⟩
  · rw [eq,split]
    rfl
  · have one := wrapper_single_frame entry children step (Or.inl rfl) (Or.inr (Or.inl sp))
    simpa [Nat.add_comm] using one.append framed

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

theorem final_ret_frame {s v t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (run : Replay s.pc (continuation s) v events t)
    (here : v.pc = sitePC s.pc 110) (link : v.readReg64 .lr = continuation s)
    (returned : t.pc = continuation s) (before : v.sp = s.sp) (after : t.sp = s.sp) :
    InvariantRetires s.pc (continuation s) (FrameSP s) events.length v t := by
  have bound := completed_final_ret entry run here link returned
  cases events with
  | nil =>
    have native := run.nativeRetires children (run.events_away entry children)
    cases native
    exact .done _ (Or.inl before)
  | cons event rest =>
    have empty : rest = [] := by
      cases rest with
      | nil => rfl
      | cons x xs => simp at bound
    subst rest
    simpa using wrapper_single_frame entry children run (Or.inl before) (Or.inl after)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- Stack-bound composition, isolating the remaining saved-link obligation at
site 109. This premise must be discharged before registration. -/
theorem completed_frame_of_restore_link {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (restoreLink : ∀ {v : State} {head : List Event}, Replay s.pc (continuation s) s head v →
      v.pc = sitePC s.pc 109 →
      ((program s.pc).evalInst instructions[109]! v).readReg64 .lr = continuation s) :
    InvariantRetires s.pc (continuation s) (FrameSP s) events.length s t := by
  obtain ⟨v,head,tail,split,headRun,here,sp,run,body⟩ := completed_through_restore_frame entry children complete
  obtain ⟨next,last,edge,target,step,tailEq,rest⟩ :=
    completed_noncall_step entry run complete.2.1 complete.2.2 here (by decide) (by decide)
  have nextFinal : next = 110 := by
    have only : ∀ i : Site, i.val ∈ wrapperEdges 109 → i = 110 := by decide +kernel
    exact only next edge
  subst next
  have restored : ((program s.pc).evalInst instructions[109]! v).sp = s.sp := by
    rw [wrapper_restore_sp s.pc v (rest.starts_running complete.2.2),sp,privateSP]
    exact BitVec.sub_add_cancel _ _
  have link := restoreLink headRun here
  have outputSP := ((complete_and_progress entry children).1 t events complete).sp
  have final := final_ret_frame entry children rest target link complete.2.1 restored outputSP
  have one := wrapper_single_frame entry children step (Or.inr (Or.inl sp)) (Or.inl restored)
  have all := body.append (one.append final)
  rw [split,tailEq]
  simpa [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using all

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

theorem restore_link_of_saved {initial v : State} (entry : Entry initial enr)
    (cursor : AfterCursor initial 109 v) :
    ((program initial.pc).evalInst instructions[109]! v).readReg64 .lr = continuation initial := by
  have aligned : v.spAligned = true := Discv5.Bucket.ARM64.sp_aligned (by rw [cursor.sp]; exact local_aligned entry)
  have left : v.mem.canRead v.sp 8 = true := by
    rw [cursor.sp]
    have grant := cursor.saved.grants 0 (by decide)
    change v.mem.canRead (privateSP initial + 0#64) 8 = true at grant
    simpa only [BitVec.add_zero] using grant
  have right : v.mem.canRead (v.sp+8#64) 8 = true := by
    rw [cursor.sp]
    exact cursor.saved.grants 1 (by decide)
  have word : v.mem.read64 (v.sp+8#64) = continuation initial := by
    rw [cursor.sp]
    have saved := cursor.saved.words 1 (by decide)
    change v.mem.read64 (privateSP initial+8#64) = (spilled initial).read64 (privateSP initial+8#64) at saved
    have value := (saved_words initial (k:=0) (by decide)).2
    change (spilled initial).read64 (privateSP initial+8#64) = continuation initial at value
    exact saved.trans value
  have effect : (program initial.pc).evalInst instructions[109]! v =
      (if !v.spAligned then v.setStatus (.Exception "SP alignment fault") else
        if !(v.mem.canRead v.sp 8 && v.mem.canRead (v.sp+8#64) 8) then
          v.setStatus (.Exception "permission fault") else
          (((v.writeReg64 .sp (v.sp+128#64)).writeReg64 (.gpr 29)
            (v.mem.read64 v.sp)).writeReg64 .lr (v.mem.read64 (v.sp+8#64))).advancePC) := by rfl
  rw [effect,aligned,left,right]
  simpa [State.writeReg64,State.advancePC,State.setPC,State.readReg64] using word

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- The committed-record route reaches the common epilogue with the saved
caller words still available. -/
theorem commit_reaches_restore {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i < 442) (phase : CopyPhase s u 83 i) :
    ∃ v events, Replay s.pc (continuation s) u events v ∧ AfterCursor s 104 v := by
  obtain ⟨a,events1,seg1,at87,_,_,_⟩ := copy_identifier_bounded_recorded entry children fit phase
  obtain ⟨b,events2,seg2,at91,_,_,_⟩ := copy_public_key_bounded_recorded entry children fit at87
  obtain ⟨c,events3,seg3,at95,_,_,_⟩ := copy_endpoint_bounded_recorded entry children fit at91
  obtain ⟨d,events4,seg4,at97,_,_,_⟩ := store_record_sequence_bounded_recorded entry fit at95
  obtain ⟨e,events5,seg5,at99,_,_,_⟩ := store_record_length_bounded_recorded entry fit at97
  obtain ⟨f,events6,seg6,at103,_,_,_,_,_,_,_,_,_,_⟩ := copy_payload_prepared_bounded_recorded entry children fit at99
  obtain ⟨move,at104⟩ := at103.cursor.move (j:=104) entry 0 21 (by decide) rfl (by decide)
  rw [at103.chosen] at move at104
  let v := writeAt f 0 (slotAddress (view s) i) (sitePC s.pc 104)
  have ready : AfterCursor s 104 v := ⟨at104.pc,at104.running,at103.saved,at103.sp⟩
  exact ⟨v,_,seg1.append (seg2.append (seg3.append (seg4.append (seg5.append (seg6.append move))))),ready⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem known_reaches_restore {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (known : findIndex s enr = some i) :
    ∃ v events, Replay s.pc (continuation s) u events v ∧ AfterCursor s 104 v := by
  by_cases fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat
  · obtain ⟨v,fitEvents,fitTrace,fitPhase,fitBound⟩ := known_fit_route_bounded entry children phase known fresh
    cases allowed : knownPermitted s i with
    | false =>
      have atReturn := fitPhase.cursor
      change Cursor s (if knownPermitted s i then 83 else 104) v at atReturn
      simp only [allowed,Bool.false_eq_true,if_false] at atReturn
      exact ⟨v,fitEvents,fitTrace,⟨atReturn.pc,atReturn.running,fitPhase.saved,fitPhase.sp⟩⟩
    | true =>
      have fit : i<442 := find_in_range (table:=(view s)) (record:=decodedRecord s enr) known
      obtain ⟨w,events,commit,saved⟩ := commit_reaches_restore entry children fit (known_commit fitPhase allowed)
      exact ⟨w,_,fitTrace.append commit,saved⟩
  · have stale : enr.seq.toNat ≤ ((view s).slots i).sequence.toNat := by omega
    obtain ⟨compared,at30⟩ := known_cmp entry phase known
    have width : (incomingSequence enr).toNat = enr.seq.toNat := by
      unfold incomingSequence
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      exact enr.seq.toBitVec.isLt
    have test : ConditionHolds .LS (knownCmp s u enr i).pstate = true := by
      change ConditionHolds .LS (Discv5.Model.Closer.ARM64.compareFlags
        (incomingSequence enr) ((view s).slots i).sequence) = true
      rw [cmp_ls,width,decide_eq_true stale]
    obtain ⟨branch,at104⟩ := at30.conditional (j:=104) entry .LS 296#64 true rfl test (by decide)
    let v := (knownCmp s u enr i).setPC (sitePC s.pc 104)
    have saved : AfterCursor s 104 v := ⟨at104.pc,at104.running,phase.saved,phase.sp⟩
    exact ⟨v,_,compared.append branch,saved⟩

theorem new_reaches_restore {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (new : findIndex s enr = none) :
    ∃ v events, Replay s.pc (continuation s) u events v ∧ AfterCursor s 104 v := by
  obtain ⟨v,fitEvents,fitTrace,fitPhase,fitBound⟩ := new_fit_route_bounded entry children phase new
  cases allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 with
  | false =>
    have atReturn := fitPhase.cursor
    simp only [allowed,Bool.false_eq_true,if_false] at atReturn
    exact ⟨v,fitEvents,fitTrace,⟨atReturn.pc,atReturn.running,fitPhase.saved,fitPhase.sp⟩⟩
  | true =>
    obtain ⟨w,selectionEvents,selection,selected,selectionBound⟩ := selected_slot_bounded entry children fitPhase allowed
    cases chosen : chosenSlot s (selectedBucket s enr) with
    | none =>
      obtain ⟨test,atReturn⟩ := select_test entry selected
      rw [if_pos chosen] at test atReturn
      let ready := (Discv5.Model.NodeCount.ARM64.writeAt w 0 0#64 (sitePC s.pc 69)).setPC (sitePC s.pc 104)
      have saved : AfterCursor s 104 ready := ⟨atReturn.pc,atReturn.running,selected.saved,selected.sp⟩
      exact ⟨ready,_,fitTrace.append (selection.append test),saved⟩
    | some i =>
      obtain ⟨x,installEvents,install,ready,installMemory,installBound⟩ := install_ready_bounded entry children selected chosen
      have fit : i<442 := chosen_in_range chosen
      obtain ⟨endState,events,commit,saved⟩ := commit_reaches_restore entry children fit ready
      exact ⟨endState,_,fitTrace.append (selection.append (install.append commit)),saved⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem reaches_restore {s : State} (entry : Entry s enr) (children : CheckedChildren) :
    ∃ v events, Replay s.pc (continuation s) s events v ∧ AfterCursor s 104 v := by
  obtain ⟨v,trace,convert,phase⟩ := convert_endpoint entry children
  by_cases missing : v.readReg64 .x0 = 0#64
  · let w := v.setPC (sitePC s.pc 104)
    have step : (program s.pc).evalInst instructions[13]! v = w := by
      change (if v.readReg64 .x0 == 0#64 then v.setPC (v.pc+364#64) else v.advancePC) = _
      rw [if_pos (beq_iff_eq.mpr missing),phase.cursor.pc,site_edge _ 13 104 364#64 (by decide)]
    have branch : Replay s.pc (continuation s) v [marked s 13] w := by
      have replay := retire_inside entry 13 phase.cursor.image phase.cursor.running phase.cursor.pc step
      change Replay s.pc (continuation s) v [.caller ⟨v.pc,none,none⟩] w at replay
      rwa [phase.cursor.pc] at replay
    have saved : AfterCursor s 104 w := ⟨rfl,phase.cursor.running,phase.saved,phase.sp⟩
    exact ⟨w,_,(prologue entry).append (convert.append branch),saved⟩
  · obtain ⟨b,eqTrace,comparison,self⟩ := compare_local entry children phase missing
    have before := (prologue entry).append (convert.append comparison)
    by_cases localNode : (view s).localId = (decodedRecord s enr).id
    · have localId : (view s).localId = Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := localNode
      have hit : b.readReg64 .x0 ≠ 0#64 := by
        rw [self.result,self.identityStable,if_pos localId]
        decide
      obtain ⟨checking,cursor⟩ := self_test entry self
      rw [if_neg hit] at cursor
      have saved : AfterCursor s 104 (afterSelfTest s b) := ⟨cursor.pc,cursor.running,self.saved,self.sp⟩
      exact ⟨_,_,before.append checking,saved⟩
    · have foreign : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := localNode
      obtain ⟨c,routeEvents,routing,routed⟩ := route entry children self foreign
      cases known : findIndex s enr with
      | none =>
        obtain ⟨w,events,run,saved⟩ := new_reaches_restore entry children routed known
        exact ⟨w,_,before.append (routing.append run),saved⟩
      | some i =>
        obtain ⟨w,events,run,saved⟩ := known_reaches_restore entry children routed known
        exact ⟨w,_,before.append (routing.append run),saved⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Every allowed entry has a real path to the final restore with the
original saved words available and the link load established. -/
theorem reaches_saved_top_pair {s : State} (entry : Entry s enr) (children : CheckedChildren) :
    ∃ v events, Replay s.pc (continuation s) s events v ∧ AfterCursor s 109 v ∧
      ((program s.pc).evalInst instructions[109]! v).readReg64 .lr = continuation s := by
  obtain ⟨start,head,run,saved⟩ := reaches_restore entry children
  obtain ⟨pop,top⟩ := popBody entry saved 5 (by decide)
  exact ⟨_,_,run.append pop,top,restore_link_of_saved entry top⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- An arbitrary machine prefix no longer than the actual pre-restore trace
has one of the three stack pointers in the declared frame. -/
theorem completed_prefix_before_restore {s t u : State} {events : List Event} {n : Nat}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) :
    ∃ (atRestore : State) (head tail : List Event), events = head ++ tail ∧
      Replay s.pc (continuation s) s head atRestore ∧ atRestore.pc = sitePC s.pc 109 ∧
      Replay s.pc (continuation s) atRestore tail t ∧
      (n ≤ head.length → FrameSP s u) := by
  obtain ⟨v,head,tail,split,run,pc,sp,rest,framed⟩ := completed_through_restore_frame entry children complete
  exact ⟨v,head,tail,split,run,pc,rest,fun bound => framed.prefix_invariant segment bound⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- Each permitted stack pointer lies between the low frame boundary and the
caller's incoming stack pointer, inclusive. -/
theorem frame_sp_bounds {s u : State} (entry : Entry s enr) (within : FrameSP s u) :
    (stack s).base.toNat ≤ u.sp.toNat ∧ u.sp.toNat ≤ s.sp.toNat := by
  have lower := entry.stackLower
  have low : (stack s).base.toNat = s.sp.toNat - 224 := stack_pointer_nat entry
  have middle : (privateSP s).toNat = s.sp.toNat - 128 := by
    unfold privateSP
    rw [BitVec.toNat_sub_of_le (by change 128 ≤ s.sp.toNat; omega)]
    rfl
  rcases within with same | same | same <;> rw [same] <;> omega

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- A wrapper trace has not yet executed the final indirect branch. Child
observations are separate from caller observations. -/
def AvoidFinalReturn (s : State) (events : List Event) : Prop :=
  ∀ access, Event.caller access ∈ events → access.pc ≠ sitePC s.pc 110

theorem AvoidFinalReturn.append {s : State} {left right : List Event}
    (a : AvoidFinalReturn s left) (b : AvoidFinalReturn s right) : AvoidFinalReturn s (left ++ right) := by
  intro access member
  rcases List.mem_append.mp member with member | member
  · exact a access member
  · exact b access member

theorem child_events_avoid_final (s : State) (kind : Child) (events : List (Observation kind)) :
    AvoidFinalReturn s (events.map (Event.child kind)) := by
  intro access member
  obtain ⟨event,_,impossible⟩ := List.mem_map.mp member
  cases impossible

theorem marked_events_avoid_final {s : State} (entry : Entry s enr) (sites : List Site)
    (notFinal : ∀ i ∈ sites, i.val ≠ 110) : AvoidFinalReturn s (sites.map (marked s)) := by
  intro access member
  obtain ⟨i,inside,equal⟩ := List.mem_map.mp member
  have pc : access.pc = sitePC s.pc i := by
    have h := congrArg (fun e : Event => eventPC e) equal
    simpa [eventPC,marked] using h.symm
  intro bad
  have same := sitePC_injective entry (pc.symm.trans bad)
  exact notFinal i inside (Fin.ext_iff.mp same)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- Before the indirect return, site 109 cannot be visited twice on an actual
replay that extends to a successful return. -/
theorem no_top_loop_before_return {s v w t : State} {events tail : List Event}
    (entry : Entry s enr) (run : Replay s.pc (continuation s) v events w)
    (here : v.pc = sitePC s.pc 109) (there : w.pc = sitePC s.pc 109)
    (avoid : AvoidFinalReturn s events) (after : Replay s.pc (continuation s) w tail t)
    (live : t.status = .Running) : v = w ∧ events = [] := by
  cases run with
  | done => exact ⟨rfl,rfl⟩
  | @next current final es site running inside pc fetch rest =>
    have same : site = 109 := sitePC_injective entry (pc.symm.trans here)
    subst site
    have nextLive := (rest.append after).starts_running live
    obtain ⟨next,edge,target⟩ := native_noncall_successor here (by decide) (by decide) nextLive
    have nextFinal : next = 110 := by
      have only : ∀ i : Site, i.val ∈ wrapperEdges 109 → i = 110 := by decide +kernel
      exact only next edge
    subst next
    cases rest with
    | done =>
      have impossible : (109 : Site) = 110 := sitePC_injective entry (there.symm.trans target)
      have : (109 : Nat) = 110 := congrArg Fin.val impossible
      contradiction
    | @next current final es site running inside pc fetch rest =>
      have same : site = 110 := sitePC_injective entry (pc.symm.trans target)
      subst site
      have forbidden := avoid (observe ((program s.pc).evalInst instructions[(109 : Site).val]! v) instructions[(110 : Site).val]!) (by simp)
      apply False.elim
      apply forbidden
      change ((program s.pc).evalInst instructions[109]! v).pc = sitePC s.pc 110
      exact target
    | child site bound pc link ready native rest =>
      exact (child_not_caller entry _ 110 (pc.symm.trans target)).elim
  | child site bound pc link ready native rest =>
    exact (child_not_caller entry _ 109 (pc.symm.trans here)).elim

end Discv5.NodeAdd.ARM64
