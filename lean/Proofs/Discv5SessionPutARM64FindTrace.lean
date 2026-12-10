import Proofs.Discv5SessionPutARM64SelectReturnTrace
import Proofs.Discv5SessionPutARM64FindPublic
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

def findLinkedInstruction (i : Instr) : Prop :=
  i ∈ Discv5.SessionFind.ARM64.instructions ∨ i ∈ Discv5.Model.ByteEqual.ARM64.instructions

def noScalarStore : Instr → Bool
  | .str .. => false
  | _ => true

theorem find_linked_no_scalar_store (i : Instr) (member : findLinkedInstruction i) : noScalarStore i = true := by
  have a : Discv5.SessionFind.ARM64.instructions.all noScalarStore = true := by decide +kernel
  have b : Discv5.Model.ByteEqual.ARM64.instructions.all noScalarStore = true := by decide +kernel
  rcases member with h | h
  · exact List.all_eq_true.mp a i h
  · exact List.all_eq_true.mp b i h

theorem find_observation_agrees (s : State) (i : Instr) (member : findLinkedInstruction i) :
    observe s i = Discv5.SessionFind.ARM64.observe s i := by
  have h := find_linked_no_scalar_store i member
  cases i <;> simp_all [observe,noScalarStore]

theorem find_fetched_instruction_member {fb : Address} {s : State} {i : Instr}
    (loaded : Discv5.SessionFind.ARM64.ImageLoaded fb s.mem)
    (site : Discv5.SessionFind.ARM64.Site)
    (pc : s.pc = Discv5.SessionFind.ARM64.sitePC fb site)
    (fetched : (Discv5.SessionFind.ARM64.program fb).fetchMem s.mem s.pc = some i) :
    findLinkedInstruction i := by
  have canonical := Discv5.SessionFind.ARM64.fetch_image loaded site
  rw [pc] at fetched
  have eq := Option.some.inj (fetched.symm.trans canonical)
  subst i
  left
  have bound : site.val < Discv5.SessionFind.ARM64.instructions.length := by
    change site.val < 42
    exact site.isLt
  rw [getElem!_pos Discv5.SessionFind.ARM64.instructions site.val bound]
  exact List.getElem_mem bound

theorem compare_fetched_instruction_member {fb cb : Address} {s : State} {i : Instr}
    (loaded : Discv5.Model.ByteEqual.ARM64.ImageLoaded cb s.mem)
    (index : Nat) (bound : index < Discv5.Model.ByteEqual.Image.arm64Words.length)
    (pc : s.pc = cb + BitVec.ofNat 64 (4*index))
    (fetched : (Discv5.SessionFind.ARM64.program fb).fetchMem s.mem s.pc = some i) :
    findLinkedInstruction i := by
  have canonical := Discv5.Model.ByteEqual.ARM64.fetch_instruction loaded index bound
  have same : (Discv5.SessionFind.ARM64.program fb).fetchMem s.mem s.pc =
      (Discv5.Model.ByteEqual.ARM64.program cb).fetchMem s.mem s.pc := by
    rfl
  rw [same,pc] at fetched
  have eq := Option.some.inj (fetched.symm.trans canonical)
  subst i
  right
  have inside : index < Discv5.Model.ByteEqual.ARM64.instructions.length := by
    change index < 11
    exact bound
  rw [getElem!_pos Discv5.Model.ByteEqual.ARM64.instructions index inside]
  exact List.getElem_mem inside

inductive FindClassified (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : FindClassified base stop s [] s
  | next {s t : State} {i : Instr} {trace : List Access} :
      s.status = .Running → s.pc ≠ stop →
      (Discv5.SessionFind.ARM64.program base).fetchMem s.mem s.pc = some i →
      findLinkedInstruction i →
      FindClassified base stop ((Discv5.SessionFind.ARM64.program base).evalInst i s) trace t →
      FindClassified base stop s (Discv5.SessionFind.ARM64.observe s i :: trace) t

/-- Concrete code-image invariant over every fetched prior of the checked lookup. -/
def FindCodeInvariant (initial : State) : Prop :=
  ∀ q prior, Discv5.SessionFind.ARM64.Replay initial.pc (Discv5.SessionFind.ARM64.returnPC initial) initial prior q →
    q.pc ≠ Discv5.SessionFind.ARM64.returnPC initial →
    (Discv5.SessionFind.ARM64.ImageLoaded initial.pc q.mem ∧
      ∃ site : Discv5.SessionFind.ARM64.Site, q.pc = Discv5.SessionFind.ARM64.sitePC initial.pc site) ∨
    (Discv5.Model.ByteEqual.ARM64.ImageLoaded (Discv5.SessionFind.ARM64.target initial.pc) q.mem ∧
      ∃ index : Nat, index < Discv5.Model.ByteEqual.Image.arm64Words.length ∧
        q.pc = Discv5.SessionFind.ARM64.target initial.pc + BitVec.ofNat 64 (4*index))

theorem classify_find_replay {initial q t : State} {head trace : List Access}
    (invariant : FindCodeInvariant initial)
    (prior : Discv5.SessionFind.ARM64.Replay initial.pc (Discv5.SessionFind.ARM64.returnPC initial) initial head q)
    (run : Discv5.SessionFind.ARM64.Replay initial.pc (Discv5.SessionFind.ARM64.returnPC initial) q trace t) :
    FindClassified initial.pc (Discv5.SessionFind.ARM64.returnPC initial) q trace t := by
  induction run generalizing head with
  | done => exact .done _
  | @next q t i trace running inside fetched rest ih =>
    have member : findLinkedInstruction i := by
      rcases invariant q head prior inside with ⟨loaded,site,pc⟩ | ⟨loaded,index,bound,pc⟩
      · exact find_fetched_instruction_member loaded site pc fetched
      · exact compare_fetched_instruction_member loaded index bound pc fetched
    have first : Discv5.SessionFind.ARM64.Replay initial.pc (Discv5.SessionFind.ARM64.returnPC initial) q
        [Discv5.SessionFind.ARM64.observe q i] ((Discv5.SessionFind.ARM64.program initial.pc).evalInst i q) :=
      .next running inside fetched (.done _)
    exact .next running inside fetched member (ih (prior.append first))

theorem classify_find_completed {s t : State} {trace : List Access}
    (invariant : FindCodeInvariant s) (done : Discv5.SessionFind.ARM64.Completed s t trace) :
    FindClassified s.pc (Discv5.SessionFind.ARM64.returnPC s) s trace t :=
  classify_find_replay invariant (.done _) done.1

theorem lift_find_classified {base stop fb fs : Address} {s t : State} {trace : List Access}
    (run : FindClassified fb fs s trace t) (outside : ∀ e ∈ trace, e.pc ≠ stop) :
    Replay base stop s trace t := by
  induction run with
  | done => exact .done _
  | @next s t i trace running inside fetched member rest ih =>
    have ne : s.pc ≠ stop := by
      have h := outside (Discv5.SessionFind.ARM64.observe s i) (by simp)
      simpa only [find_observe_pc] using h
    have tail : ∀ e ∈ trace, e.pc ≠ stop := by
      intro e he; exact outside e (by simp [he])
    have fetch : (program base).fetchMem s.mem s.pc = some i := by
      simpa [program, Discv5.SessionFind.ARM64.program, Program.fetchMem, Program.externAt?, Program.ofWords] using fetched
    have eval : (program base).evalInst i s = (Discv5.SessionFind.ARM64.program fb).evalInst i s := by rfl
    have obs := find_observation_agrees s i member
    simpa only [← obs,eval] using Replay.next running ne fetch (by simpa only [← eval] using ih tail)

theorem find_call_public_trace_classified {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (15 : Site)) (pb : b.pc = sitePC base (15 : Site))
    (outside : sitePC base (15 : Site) ≠ stop)
    (ea : Discv5.SessionFind.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))))
    (eb : Discv5.SessionFind.ARM64.Entry ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))))
    (same : FindPublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64)))
      ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))))
    (stopA : ¬Discv5.SessionFind.ARM64.CodeRegion ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))) stop)
    (stopB : ¬Discv5.SessionFind.ARM64.CodeRegion ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))) stop) :
    ∃ ta tb xa xb,
      Discv5.SessionFind.ARM64.Completed ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))) ta xa ∧
      Discv5.SessionFind.ARM64.Completed ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))) tb xb ∧
      ta.readReg64 .x0 = tb.readReg64 .x0 ∧
      (FindClassified ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))).pc
        (Discv5.SessionFind.ARM64.returnPC ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))))
        ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))) xa ta →
       FindClassified ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))).pc
        (Discv5.SessionFind.ARM64.returnPC ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))))
        ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))) xb tb →
       ∃ trace, Replay base stop a trace ta ∧ Replay base stop b trace tb) := by
  obtain ⟨ta,xa,ba,da,_⟩ := find_call_equal la ra pa (pa ▸ outside) ea
  obtain ⟨tb,xb,bb,db,_⟩ := find_call_equal lb rb pb (pb ▸ outside) eb
  have checked := find_checked_public2 ea eb same da db
  have equalTrace := checked.1
  have resultEq := checked.2
  refine ⟨ta,tb,xa,xb,da,db,resultEq,?_⟩
  intro ca cb
  have liftA := lift_find_classified (base := base) ca (find_trace_outside ea da stopA)
  have liftB := lift_find_classified (base := base) cb (find_trace_outside eb db stopB)
  have obs : observe a (.bl (-236)) = observe b (.bl (-236)) := by
    simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,pa,pb]
  refine ⟨_, Replay.append ba liftA, ?_⟩
  rw [obs,equalTrace]
  exact Replay.append bb liftB

/-- The checked lookup preserves caller argument registers and the stack pointer. -/
theorem find_completed_caller_regs {s t : State} {trace : List Access}
    (entry : Discv5.SessionFind.ARM64.Entry ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-236#64))))
    (done : Discv5.SessionFind.ARM64.Completed ((s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+(-236#64))) t trace) :
    t.sp = s.sp ∧ ∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 28) →
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have abi := ARM64.discv5_session_find.equal.abi _ _ _ entry done
  refine ⟨?_,?_⟩
  · simpa [State.setPC,State.writeReg64] using abi.2.1
  · intro r member
    have pres : Discv5.SessionFind.ARM64.preservedRegister r = true := by
      rcases member with h|h|h|h|h|h <;> subst r <;> decide
    have ne : r ≠ 30#5 := by
      rcases member with h|h|h|h|h|h <;> subst r <;> decide
    simpa [State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,ne] using
      abi.2.2.2 r pres

set_option maxRecDepth 16384 in
/-- Checked find preserves the public table pointer and marker values used by
both runs of the selection scan, including the readability grants. -/
theorem find_public_scan_loans {a b ta tb : State} {xa xb : List Access}
    (ea : Discv5.SessionFind.ARM64.Entry a) (eb : Discv5.SessionFind.ARM64.Entry b)
    (da : Discv5.SessionFind.ARM64.Completed a ta xa) (db : Discv5.SessionFind.ARM64.Completed b tb xb)
    (ctxA : a.readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context a)
    (ctxB : b.readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context b)
    (sameWord : a.mem.read64 (Discv5.SessionFind.ARM64.context a) = b.mem.read64 (Discv5.SessionFind.ARM64.context b))
    (sameMarkers : ∀ j < 256, (Discv5.SessionFind.ARM64.slotData a j).marker =
      (Discv5.SessionFind.ARM64.slotData b j).marker) :
    ta.mem.read64 (ta.readReg64 (.gpr 28)+8#64) = tb.mem.read64 (tb.readReg64 (.gpr 28)+8#64) ∧
    (∀ j < 256, ta.mem.canRead (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table a) j+64#64) 8 = true ∧
      tb.mem.canRead (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table a) j+64#64) 8 = true ∧
      ta.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table a) j+64#64) =
      tb.mem.read64 (Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table a) j+64#64)) := by
  have af := find_preserves_scan_loans ea da ctxA
  have bf := find_preserves_scan_loans eb db ctxB
  have sameTable : Discv5.SessionFind.ARM64.table a = Discv5.SessionFind.ARM64.table b := by
    simp only [Discv5.SessionFind.ARM64.table,sameWord]
  refine ⟨?_,?_⟩
  · exact af.2.2.1.trans (sameWord.trans bf.2.2.1.symm)
  · intro j hj
    refine ⟨af.2.2.2.1 j hj, ?_, ?_⟩
    · simpa [sameTable] using bf.2.2.2.1 j hj
    · rw [af.2.2.2.2 j hj, sameTable, bf.2.2.2.2 j hj]
      exact sameMarkers j hj

theorem find_completed_select_ready {base stop : Address} {s t : State} {trace : List Access}
    (loaded : ImageLoaded base s.mem) (entry : Discv5.SessionFind.ARM64.Entry s)
    (done : Discv5.SessionFind.ARM64.Completed s t trace)
    (returnPC : Discv5.SessionFind.ARM64.returnPC s = sitePC base (16 : Site))
    (savedContext : s.readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context s)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬(Discv5.SessionFind.ARM64.stack s).Contains (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop) :
    SelectReady base stop t (Discv5.SessionFind.ARM64.slotData s) := by
  have image := find_preserves_caller_image loaded entry done separate
  have loans := find_preserves_scan_loans entry done savedContext
  have tpc : t.pc = sitePC base (16 : Site) := done.2.1.trans returnPC
  have table : t.mem.read64 (t.readReg64 (.gpr 28)+8#64) + 0x30db0#64 = Discv5.SessionFind.ARM64.table s := by
    rw [loans.2.2.1]
    rfl
  have point (j : Nat) : scanSlot (Discv5.SessionFind.ARM64.table s) j =
      Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) j := by
    simp [scanSlot, Discv5.SessionFind.ARM64.slotAddress, Discv5.SessionFind.slotSize, Nat.mul_comm]
  refine ⟨image,done.2.2,tpc,stops,fun _ => loans.2.1,?_,?_⟩
  · intro _ j hj
    rw [table,point]
    exact loans.2.2.2.1 j hj
  · intro _ j hj
    rw [table,point]
    exact loans.2.2.2.2 j hj

theorem paired_find_select_ready {base stop : Address} {a b ta tb : State} {xa xb : List Access}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ea : Discv5.SessionFind.ARM64.Entry a) (eb : Discv5.SessionFind.ARM64.Entry b)
    (da : Discv5.SessionFind.ARM64.Completed a ta xa) (db : Discv5.SessionFind.ARM64.Completed b tb xb)
    (retA : Discv5.SessionFind.ARM64.returnPC a = sitePC base (16 : Site))
    (retB : Discv5.SessionFind.ARM64.returnPC b = sitePC base (16 : Site))
    (ctxA : a.readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context a)
    (ctxB : b.readReg64 (.gpr 28)+8#64 = Discv5.SessionFind.ARM64.context b)
    (sepA : ∀ (i : Site) (j : Nat), j < 4 → ¬(Discv5.SessionFind.ARM64.stack a).Contains (sitePC base i + BitVec.ofNat 64 j))
    (sepB : ∀ (i : Site) (j : Nat), j < 4 → ¬(Discv5.SessionFind.ARM64.stack b).Contains (sitePC base i + BitVec.ofNat 64 j))
    (stops : ∀ i : Site, 16 ≤ i.val → i.val ≤ 34 → sitePC base i ≠ stop)
    (sameWord : a.mem.read64 (Discv5.SessionFind.ARM64.context a) = b.mem.read64 (Discv5.SessionFind.ARM64.context b))
    (sameMarkers : ∀ j < 256, (Discv5.SessionFind.ARM64.slotData a j).marker = (Discv5.SessionFind.ARM64.slotData b j).marker) :
    SelectReady base stop ta (Discv5.SessionFind.ARM64.slotData a) ∧
    SelectReady base stop tb (Discv5.SessionFind.ARM64.slotData b) ∧
    ta.mem.read64 (ta.readReg64 (.gpr 28)+8#64) = tb.mem.read64 (tb.readReg64 (.gpr 28)+8#64) := by
  exact ⟨find_completed_select_ready la ea da retA ctxA sepA stops,
    find_completed_select_ready lb eb db retB ctxB sepB stops,
    (find_public_scan_loans ea eb da db ctxA ctxB sameWord sameMarkers).1⟩

theorem find_call_public_trace_of_invariants {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (15 : Site)) (pb : b.pc = sitePC base (15 : Site))
    (outside : sitePC base (15 : Site) ≠ stop)
    (ea : Discv5.SessionFind.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))))
    (eb : Discv5.SessionFind.ARM64.Entry ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))))
    (same : FindPublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64)))
      ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))))
    (stopA : ¬Discv5.SessionFind.ARM64.CodeRegion ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))) stop)
    (stopB : ¬Discv5.SessionFind.ARM64.CodeRegion ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))) stop)
    (invA : FindCodeInvariant ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))))
    (invB : FindCodeInvariant ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64)))) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.readReg64 .x0 = tb.readReg64 .x0 ∧ ta.pc = sitePC base (16 : Site) ∧ tb.pc = sitePC base (16 : Site) := by
  obtain ⟨ta,tb,xa,xb,da,db,eq,finish⟩ :=
    find_call_public_trace_classified la lb ra rb pa pb outside ea eb same stopA stopB
  obtain ⟨trace,runA,runB⟩ := finish (classify_find_completed invA da) (classify_find_completed invB db)
  have apc : ta.pc = sitePC base (16 : Site) := by
    have h := da.2.1
    simpa [Discv5.SessionFind.ARM64.returnPC,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pa,sitePC,BitVec.add_assoc] using h
  have bpc : tb.pc = sitePC base (16 : Site) := by
    have h := db.2.1
    simpa [Discv5.SessionFind.ARM64.returnPC,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pb,sitePC,BitVec.add_assoc] using h
  exact ⟨trace,ta,tb,runA,runB,eq,apc,bpc⟩

theorem find_call_public_trace_state {base stop : Address} {a b : State}
    (la : ImageLoaded base a.mem) (lb : ImageLoaded base b.mem)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (15 : Site)) (pb : b.pc = sitePC base (15 : Site))
    (outside : sitePC base (15 : Site) ≠ stop)
    (ea : Discv5.SessionFind.ARM64.Entry ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))))
    (eb : Discv5.SessionFind.ARM64.Entry ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))))
    (same : FindPublicEq ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64)))
      ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))))
    (stopA : ¬Discv5.SessionFind.ARM64.CodeRegion ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))) stop)
    (stopB : ¬Discv5.SessionFind.ARM64.CodeRegion ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64))) stop)
    (invA : FindCodeInvariant ((a.writeReg64 .lr (a.pc+4#64)).setPC (a.pc+(-236#64))))
    (invB : FindCodeInvariant ((b.writeReg64 .lr (b.pc+4#64)).setPC (b.pc+(-236#64)))) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.readReg64 .x0 = tb.readReg64 .x0 ∧ ta.pc = sitePC base (16 : Site) ∧ tb.pc = sitePC base (16 : Site) ∧
      ta.sp = a.sp ∧ tb.sp = b.sp ∧
      (∀ r : BitVec 5, (r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 28) →
        ta.readReg64 (.gpr r) = a.readReg64 (.gpr r) ∧ tb.readReg64 (.gpr r) = b.readReg64 (.gpr r)) := by
  obtain ⟨ta,tb,xa,xb,da,db,eq,finish⟩ :=
    find_call_public_trace_classified la lb ra rb pa pb outside ea eb same stopA stopB
  obtain ⟨trace,runA,runB⟩ := finish (classify_find_completed invA da) (classify_find_completed invB db)
  have apc : ta.pc = sitePC base (16 : Site) := by
    have h := da.2.1
    simpa [Discv5.SessionFind.ARM64.returnPC,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pa,sitePC,BitVec.add_assoc] using h
  have bpc : tb.pc = sitePC base (16 : Site) := by
    have h := db.2.1
    simpa [Discv5.SessionFind.ARM64.returnPC,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,pb,sitePC,BitVec.add_assoc] using h
  have aframe := find_completed_caller_regs ea da
  have bframe := find_completed_caller_regs eb db
  exact ⟨trace,ta,tb,runA,runB,eq,apc,bpc,aframe.1,bframe.1,
    fun r h => ⟨aframe.2 r h,bframe.2 r h⟩⟩


end Discv5.SessionPut.ARM64
