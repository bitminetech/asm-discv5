import Proofs.Discv5EntrySetRISCV64FailureWrite
import Proofs.Discv5EntrySetRISCV64StartGranted

namespace Discv5.EntrySet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement push_sp view savedGpr)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

set_option linter.unusedSimpArgs false

def spillsTrace (p : Placement) (s : Machine) (base : Address) : (n : Nat) → n ≤ 13 → List Access
  | 0, _ => [observation s base 0]
  | n + 1, fits => spillsTrace p s base n (by omega) ++
      [observation (pushState p s base n) base ⟨n + 1, by omega⟩]

theorem spills_trace_run {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fits : n ≤ 13) :
    Replay base (link s) s (spillsTrace p s base n fits) (pushState p s base n) := by
  induction n with
  | zero => exact allocate_stack entry
  | succ n ih =>
    simpa [spillsTrace] using (ih (by omega)).append (spill_one entry n (by omega))

theorem spill_event_public {p q : Placement} {s t : Machine} {base : Address}
    (pub : SamePublic p q s t) (n : Nat) (fits : n < 13) :
    observation (pushState p s base n) base ⟨n + 1, by omega⟩ =
    observation (pushState q t base n) base ⟨n + 1, by omega⟩ := by
  have op := (spill_opcode n fits ⟨n + 1, by omega⟩ rfl).2.2
  have left := push_sp p s base n
  have right := push_sp q t base n
  unfold observation observe
  rw [op]
  simp [baseRegister, left, right, stack]
  simpa [Discv5.Bucket.RISCV64.stack,Discv5.Bucket.RISCV64.stackPointer,stackPointer] using congrArg (fun x => x - 112#64) pub.stack

theorem spills_trace_public {p q : Placement} {s t : Machine} {base : Address}
    (pub : SamePublic p q s t) (n : Nat) (fits : n ≤ 13) :
    spillsTrace p s base n fits = spillsTrace q t base n fits := by
  induction n with
  | zero => simp [spillsTrace, observation, observe, siteAt, sites]
  | succ n ih =>
    simp only [spillsTrace]
    rw [ih (by omega), spill_event_public pub n (by omega)]


theorem spills_trace_length (p : Placement) (s : Machine) (base : Address)
    (n : Nat) (fits : n ≤ 13) : (spillsTrace p s base n fits).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spillsTrace, ih (by omega)]

/-- Every completed execution starts with the canonical public save trace. -/
theorem completed_spills_prefix {p : Placement} {s final : Machine} {base : Address}
    {trace : List Access} (entry : Entry p s base) (run : Completed base s final trace) :
    ∃ suffix, trace = spillsTrace p s base 13 (by decide) ++ suffix ∧
      Replay base (link s) (pushState p s base 13) suffix final :=
  replay_trace_prefix entry run.1 run.2 (spills_trace_run entry 13 (by decide))



def setupTrace (s : Machine) (base : Address) : List Access :=
  [observation s base 14, observation s base 15, observation s base 16,
   observation s base 17, observation s base 18]

theorem setup_event_public (s t : Machine) (base : Address) (i : SiteIndex)
    (member : i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18) :
    observation s base i = observation t base i := by
  rcases member with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem setup_trace_public (s t : Machine) (base : Address) : setupTrace s base = setupTrace t base := by
  unfold setupTrace
  rw [setup_event_public s t base 14 (by decide), setup_event_public s t base 15 (by decide),
    setup_event_public s t base 16 (by decide), setup_event_public s t base 17 (by decide),
    setup_event_public s t base 18 (by decide)]

private theorem public_pushed_input (p : Placement) (s : Machine) (base : Address) (n : Nat)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (sp : r ≠ .x2) :
    (pushState p s base n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero =>
    unfold pushState Discv5.Bucket.RISCV64.pushState Discv5.Bucket.RISCV64.allocation
    simp only [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,read_put_other _ _ _ _ sp]
  | succ n ih =>
    simp only [pushState,Discv5.Bucket.RISCV64.pushState,read_put_other _ _ _ _ pc,
      Discv5.Bucket.RISCV64.word_regs,read_put_other _ _ _ _ next]
    exact ih

theorem setup_trace_witness {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧ trace = spillsTrace p s base 13 (by decide) ++ setupTrace s base ∧ Cursor p s base 19 t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (keyLoan s).base ∧
      t.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan s).size) ∧
      t.regs.get? .x20 = some (valueLoan s).base ∧
      t.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan s).size) ∧
      t.mem = (spillMemory p s 13).mem ∧
      (∀ a, Readable s a → ¬(stack s).Contains a → (view p t).byteAt a = (view p s).byteAt a) := by
  have start := spills_trace_run entry 13 (by decide)
  let u := pushState p s base 13
  have c : Cursor p s base 14 u :=
    ⟨prologue_frame entry 13 (by decide),Discv5.Bucket.RISCV64.push_pc p s base 13,
      Discv5.Bucket.RISCV64.push_sp p s base 13⟩
  have reg10 : u.regs.get? .x10 = some (stateAddress s) :=
    (public_pushed_input p s base 13 .x10 (by decide) (by decide) (by decide)).trans entry.stateReg
  have reg11 : u.regs.get? .x11 = some (keyLoan s).base :=
    (public_pushed_input p s base 13 .x11 (by decide) (by decide) (by decide)).trans entry.keyReg
  have reg12 : u.regs.get? .x12 = some (BitVec.ofNat 64 (keyLoan s).size) :=
    (public_pushed_input p s base 13 .x12 (by decide) (by decide) (by decide)).trans entry.keyLengthReg
  have reg13 : u.regs.get? .x13 = some (valueLoan s).base :=
    (public_pushed_input p s base 13 .x13 (by decide) (by decide) (by decide)).trans entry.valueReg
  have reg14 : u.regs.get? .x14 = some (BitVec.ofNat 64 (valueLoan s).size) :=
    (public_pushed_input p s base 13 .x14 (by decide) (by decide) (by decide)).trans entry.valueLengthReg
  obtain ⟨a,ca⟩ := c.moveAt (j := (15 : SiteIndex)) entry .x9 .x10 (stateAddress s)
    (by simpa [prepared,Gpr.read,read_put_other] using reg10) rfl rfl
  obtain ⟨b,cb⟩ := ca.moveAt (j := (16 : SiteIndex)) entry .x18 .x11 (keyLoan s).base
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using reg11) rfl rfl
  obtain ⟨d,cd⟩ := cb.moveAt (j := (17 : SiteIndex)) entry .x19 .x12 (BitVec.ofNat 64 (keyLoan s).size)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using reg12) rfl rfl
  obtain ⟨e,ce⟩ := cd.moveAt (j := (18 : SiteIndex)) entry .x20 .x13 (valueLoan s).base
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using reg13) rfl rfl
  obtain ⟨f,cf⟩ := ce.moveAt (j := (19 : SiteIndex)) entry .x21 .x14 (BitVec.ofNat 64 (valueLoan s).size)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using reg14) rfl rfl
  refine ⟨_,_,((((start.append a).append b).append d).append e).append f,by
    simp only [setupTrace, List.append_assoc]
    congr 1 <;> first
      | exact setup_event_public _ _ base 14 (by decide)
      | exact setup_event_public _ _ base 15 (by decide)
      | exact setup_event_public _ _ base 16 (by decide)
      | exact setup_event_public _ _ base 17 (by decide)
      | exact setup_event_public _ _ base 18 (by decide),cf,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]
  all_goals try exact Discv5.Bucket.RISCV64.push_mem p s base 13
  intro a readable away
  exact push_preserves_readable entry readable away 13 (by decide)


theorem completed_setup_prefix {p : Placement} {s final : Machine} {base : Address}
    {trace : List Access} (entry : Entry p s base) (run : Completed base s final trace) :
    ∃ suffix, trace = (spillsTrace p s base 13 (by decide) ++ setupTrace s base) ++ suffix := by
  obtain ⟨head,u,path,shape,_⟩ := setup_trace_witness entry
  obtain ⟨suffix,equal,_⟩ := replay_trace_prefix entry run.1 run.2 path
  exact ⟨suffix,by rw [← shape]; exact equal⟩

theorem completed_public_setup_prefix {p q : Placement} {s t final other : Machine} {base : Address}
    {traceA traceB : List Access} (left : Entry p s base) (right : Entry q t base)
    (pub : SamePublic p q s t) (runA : Completed base s final traceA) (runB : Completed base t other traceB) :
    ∃ suffixA suffixB head, traceA = head ++ suffixA ∧ traceB = head ++ suffixB ∧ head.length = 19 := by
  obtain ⟨suffixA,a⟩ := completed_setup_prefix left runA
  obtain ⟨suffixB,b⟩ := completed_setup_prefix right runB
  refine ⟨suffixA,suffixB,spillsTrace p s base 13 (by decide) ++ setupTrace s base,a,?_,?_⟩
  · rw [spills_trace_public pub,setup_trace_public s t base]
    exact b
  · simp [List.length_append,spills_trace_length,setupTrace]


def scanStartTrace (s : Machine) (base : Address) : List Access :=
  [⟨sitePC base 19, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 19) (siteAt 19).encoding,
    some (countAddress s, 8), none⟩, observation s base 20]

theorem scan_start_trace_public {p q : Placement} {s t : Machine} {base : Address}
    (pub : SamePublic p q s t) : scanStartTrace s base = scanStartTrace t base := by
  have same : countAddress s = countAddress t := by simp [countAddress,pub.state]
  unfold scanStartTrace
  rw [same]
  rfl

private theorem public_mappedBytes_congr_at {m n : LinuxMapping} (a : Address) (width : Nat)
    (same : ∀ j < width, m.byteAt (a + BitVec.ofNat 64 j) = n.byteAt (a + BitVec.ofNat 64 j)) :
    mappedBytes m a width = mappedBytes n a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih =>
    have first : m.byteAt a = n.byteAt a := by
      simpa only [BitVec.add_zero] using same 0 (by omega)
    cases width with
    | zero => exact first
    | succ width =>
      have rest := ih (a + 1#64) (fun j hj => by
        rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (1 + j) from address_offset a 1 j]
        exact same (1 + j) (by omega))
      change (mappedBytes m (a + 1#64) (width + 1) ++ m.byteAt a) =
        (mappedBytes n (a + 1#64) (width + 1) ++ n.byteAt a)
      rw [rest, first]

theorem scan_start_trace_witness {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧ trace = (spillsTrace p s base 13 (by decide) ++ setupTrace s base) ++ scanStartTrace s base ∧ Cursor p s base 21 t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (keyLoan s).base ∧
      t.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan s).size) ∧
      t.regs.get? .x20 = some (valueLoan s).base ∧
      t.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan s).size) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x23 = some (mappedBytes (view p s) (countAddress s) 8) ∧
      t.mem = (spillMemory p s 13).mem ∧
      (∀ a, Readable s a → ¬(stack s).Contains a → (view p t).byteAt a = (view p s).byteAt a) := by
  obtain ⟨trace, u, start, shape, c, r9, r18, r19, r20, r21, memory, preserved⟩ := setup_trace_witness entry
  have span (i : Nat) (fit : i < 8) : Readable s (countAddress s + BitVec.ofNat 64 i) :=
    ⟨table s, by simp [readRegions], count_inside entry i fit⟩
  have aligned : (stateAddress s + (496 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    simpa [countAddress,countOffset] using count_aligned entry
  have val : mappedBytes (view p u) (countAddress s) 8 = mappedBytes (view p s) (countAddress s) 8 := by
    apply public_mappedBytes_congr_at
    intro i fit
    apply preserved _ (span i fit)
    intro inStack
    exact entry.stackApart (table s) (by simp) _ inStack (count_inside entry i fit)
  obtain ⟨a, ca⟩ := c.loadAt (j := (20 : SiteIndex)) entry .x9 .x23 (stateAddress s) 496
    (by simpa [prepared,Gpr.read,read_put_other] using r9)
    (by simpa [countAddress,countOffset] using span) aligned rfl rfl
  obtain ⟨b, cb⟩ := ca.addAt (j := (21 : SiteIndex)) entry .x22 .zero 0 0 rfl rfl rfl
  refine ⟨_,_,(start.append a).append b,by
    rw [shape]
    simp only [scanStartTrace,List.append_assoc]
    apply congrArg (spillsTrace p s base 13 (by decide) ++ ·)
    apply congrArg (setupTrace s base ++ ·)
    have eq19 : observation u base 19 =
        ⟨sitePC base 19, Discv5.LogDistance.RISCV64.granulesAt (sitePC base 19) (siteAt 19).encoding,
          some (countAddress s, 8), none⟩ := by
      change Access.mk _ _ (some (((u.regs.get? .x9).getD 0) + (496#12).signExtend 64, 8)) none = _
      simp [r9,countAddress,countOffset]
    simp only [eq19, List.singleton_append]
    rfl,cb,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put,val,countAddress,countOffset,r9,r18,r19,r20,r21]
  all_goals try simpa [countAddress,countOffset] using val
  all_goals try exact memory
  intro addr readable away
  exact preserved addr readable away


theorem completed_scan_start_prefix {p : Placement} {s final : Machine} {base : Address}
    {trace : List Access} (entry : Entry p s base) (run : Completed base s final trace) :
    ∃ suffix, trace = ((spillsTrace p s base 13 (by decide) ++ setupTrace s base) ++ scanStartTrace s base) ++ suffix := by
  obtain ⟨head,u,path,shape,_⟩ := scan_start_trace_witness entry
  obtain ⟨suffix,equal,_⟩ := replay_trace_prefix entry run.1 run.2 path
  exact ⟨suffix,by rw [← shape]; exact equal⟩

theorem completed_public_scan_start_prefix {p q : Placement} {s t final other : Machine} {base : Address}
    {traceA traceB : List Access} (left : Entry p s base) (right : Entry q t base)
    (pub : SamePublic p q s t) (runA : Completed base s final traceA) (runB : Completed base t other traceB) :
    ∃ suffixA suffixB head, traceA = head ++ suffixA ∧ traceB = head ++ suffixB ∧ head.length = 21 := by
  obtain ⟨suffixA,a⟩ := completed_scan_start_prefix left runA
  obtain ⟨suffixB,b⟩ := completed_scan_start_prefix right runB
  refine ⟨suffixA,suffixB,(spillsTrace p s base 13 (by decide) ++ setupTrace s base) ++ scanStartTrace s base,a,?_,?_⟩
  · rw [spills_trace_public pub,setup_trace_public s t base,scan_start_trace_public pub]
    exact b
  · simp [List.length_append,spills_trace_length,setupTrace,scanStartTrace]



def restoresTrace (initial start : Machine) (base : Address) : (n : Nat) → n ≤ 13 → List Access
  | 0, _ => []
  | n + 1, fits => restoresTrace initial start base n (by omega) ++
      [observation (restored initial start base n) base ⟨77 + n, by omega⟩]

theorem restores_trace_run {p : Placement} {s start : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s start)
    (pc : start.regs.get? .PC = some (restorePC base 0))
    (stack : start.regs.get? .x2 = some (stack s).base) (spilled : SpillIntact p s start)
    (n : Nat) (fits : n ≤ 13) :
    Replay base (link s) start (restoresTrace s start base n fits) (restored s start base n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    simpa [restoresTrace] using (ih (by omega)).append (restore_one entry frame pc stack spilled n (by omega))

theorem restores_event_public {p q : Placement} {s t start other : Machine} {base : Address}
    (pub : SamePublic p q s t)
    (leftStack : start.regs.get? .x2 = some (stack s).base)
    (rightStack : other.regs.get? .x2 = some (stack t).base)
    (n : Nat) (fits : n < 13) :
    observation (restored s start base n) base ⟨77 + n, by omega⟩ =
      observation (restored t other base n) base ⟨77 + n, by omega⟩ := by
  have op := (restore_opcode n fits ⟨77+n, by omega⟩ rfl).2.2
  have left := (restored_keep s start base n .x2 (.inl rfl)).trans leftStack
  have right := (restored_keep t other base n .x2 (.inl rfl)).trans rightStack
  unfold observation observe
  rw [op]
  simp [baseRegister, left, right, stack, pub.stack]

theorem restores_trace_public {p q : Placement} {s t start other : Machine} {base : Address}
    (pub : SamePublic p q s t)
    (leftStack : start.regs.get? .x2 = some (stack s).base)
    (rightStack : other.regs.get? .x2 = some (stack t).base)
    (n : Nat) (fits : n ≤ 13) :
    restoresTrace s start base n fits = restoresTrace t other base n fits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [restoresTrace]
    rw [ih (by omega), restores_event_public pub leftStack rightStack n (by omega)]


open Discv5.CandidateFind.RISCV64 (executeScalar)
open Discv5.Bucket.RISCV64 (saved_put add_immediate advance advanceData put_replace)
private theorem deallocate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (atPC : s.regs.get? .PC = some (base + 250#64)) (sp : s.regs.get? .x2 = some (stack initial).base) :
    Replay base (link initial) s [observation s base 90]
      (advanceData s (base + 252#64) .x2 (stackPointer initial)) := by
  let next := put s .nextPC (base + 252#64)
  have read : (rX_bits (.Regidx 2)).run next = .ok (stack initial).base next := by
    have sr : next.regs.get? .x2 = some (stack initial).base := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read next .x2 _ sr]
  have total : (stack initial).base + 112#64 = stackPointer initial := by
    change stackPointer initial - 112#64 + 112#64 = stackPointer initial
    exact BitVec.sub_add_cancel _ _
  have updated : (wX_bits (.Regidx 2) ((stack initial).base + (112 : BitVec 12).signExtend 64)).run next =
      .ok () (put next .x2 (stackPointer initial)) := by
    erw [show (112 : BitVec 12).signExtend 64 = 112#64 from rfl, total]
    rfl
  have effect : (executeScalar (siteAt 90).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 90).offset + BitVec.ofNat 64 (siteAt 90).encoding.width)) =
      .ok (.Retire_Success ()) (put next .x2 (stackPointer initial)) := by
    change (executeScalar (.ITYPE (112, .Regidx 2, .Regidx 2, .ADDI))).run (put s .nextPC (base + 250#64 + 2#64)) = _
    have fall : base + 250#64 + 2#64 = base + 252#64 := by rw [BitVec.add_assoc]; rfl
    rw [fall]
    exact add_immediate 112 (.Regidx 2) (.Regidx 2) (stack initial).base read updated
  exact retire_at 90 entry frame atPC effect
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

private theorem return_link {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (atPC : s.regs.get? .PC = some (base + 252#64)) (ra : s.regs.get? .x1 = some (link initial)) :
    Replay base (link initial) s [observation s base 91] (advance s (link initial)) := by
  let next := put s .nextPC (base + 254#64)
  have nextFrame := frame.put .nextPC (base + 254#64) rfl
  obtain ⟨compressed, noLandingPad, _⟩ := entry.platform.profile next nextFrame.stable.1
  have aligned := halfword_aligned_of_toNat _ entry.linkAligned
  have native := run_link_return next (link initial) (base + 254#64)
    ((read_put_other _ _ _ _ (by decide)).trans ra) (read_put _ _ _) aligned compressed noLandingPad
  have effect : (executeScalar (siteAt 91).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 91).offset + BitVec.ofNat 64 (siteAt 91).encoding.width)) =
      .ok (.Retire_Success ()) (put s .nextPC (link initial)) := by
    change (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run (put s .nextPC (base + 252#64 + 2#64)) = _
    have fall : base + 252#64 + 2#64 = base + 254#64 := by rw [BitVec.add_assoc]; rfl
    rw [fall]
    simpa only [next, put_replace] using native
  exact retire_at 91 entry frame atPC effect (read_put _ _ _)

theorem restore_complete_witness {p : Placement} {initial start : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial start)
    (pc : start.regs.get? .PC = some (restorePC base 0))
    (sp : start.regs.get? .x2 = some (stack initial).base) (mem : SpillIntact p initial start) :
    ∃ final, Replay base (link initial) start
      (restoresTrace initial start base 13 (by decide) ++ [observation initial base 90, observation initial base 91]) final ∧
      final.regs.get? .PC = some (link initial) := by
  let spill := restored initial start base 13
  let popped := advanceData spill (base + 252#64) .x2 (stackPointer initial)
  let final := advance popped (link initial)
  have native := restores_trace_run entry frame pc sp mem 13 (by decide)
  have frameRestored : Frame p initial spill := restored_frame frame 13
  have stackRestored : spill.regs.get? .x2 = some (stack initial).base :=
    (restored_keep initial start base 13 .x2 (.inl rfl)).trans sp
  have release := deallocate entry frameRestored (restored_pc pc 13) stackRestored
  have framePopped : Frame p initial popped := advance_data_frame frameRestored _ .x2 _ rfl
  have saved (i : Nat) (fit : i < 13) : savedGpr popped i = savedGpr initial i := by
    unfold popped advanceData
    rw [saved_put .PC _ _ (.inl rfl), saved_put .x2 _ _ (.inr (.inr rfl)),
      saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact restored_saved entry 13 i (by decide) fit
  have ra : popped.regs.get? .x1 = some (link initial) := (saved 0 (by decide)).trans entry.linkReg
  have last := return_link entry framePopped (read_put _ _ _) ra
  refine ⟨final, ?_, read_put _ _ _⟩
  have ev90 : observation spill base 90 = observation initial base 90 := rfl
  have ev91 : observation popped base 91 = observation initial base 91 := rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append, ev90, ev91] using (native.append release).append last




theorem restore_trace_public {p q : Placement} {s t a b : Machine} {base : Address}
    (pub : SamePublic p q s t)
    (leftStack : a.regs.get? .x2 = some (stack s).base)
    (rightStack : b.regs.get? .x2 = some (stack t).base) :
    restoresTrace s a base 13 (by decide) ++ [observation s base 90,observation s base 91] =
      restoresTrace t b base 13 (by decide) ++ [observation t base 90,observation t base 91] := by
  rw [restores_trace_public pub leftStack rightStack 13 (by decide)]
  rfl

theorem completed_restore_public {p q : Placement} {s t a b final other : Machine} {base : Address}
    {traceA traceB : List Access} (left : Entry p s base) (right : Entry q t base)
    (pub : SamePublic p q s t)
    (frameA : Frame p s a) (pcA : a.regs.get? .PC = some (restorePC base 0))
    (spA : a.regs.get? .x2 = some (stack s).base) (spillsA : SpillIntact p s a)
    (frameB : Frame q t b) (pcB : b.regs.get? .PC = some (restorePC base 0))
    (spB : b.regs.get? .x2 = some (stack t).base) (spillsB : SpillIntact q t b)
    (runA : Replay base (link s) a traceA final) (retA : final.regs.get? .PC = some (link s))
    (runB : Replay base (link t) b traceB other) (retB : other.regs.get? .PC = some (link t)) :
    traceA = traceB := by
  obtain ⟨v,canonA,returnA⟩ := restore_complete_witness left frameA pcA spA spillsA
  obtain ⟨w,canonB,returnB⟩ := restore_complete_witness right frameB pcB spB spillsB
  have eqA := (replay_trace_unique left runA retA canonA returnA).1
  have eqB := (replay_trace_unique right runB retB canonB returnB).1
  rw [eqA,eqB]
  exact restore_trace_public pub spA spB

end Discv5.EntrySet.RISCV64
