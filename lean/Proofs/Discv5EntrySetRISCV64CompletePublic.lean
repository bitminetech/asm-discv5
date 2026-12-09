import Proofs.Discv5EntrySetRISCV64InstallPublic
import Proofs.Discv5EntrySetRISCV64ScanPublic
import Proofs.Discv5EntrySetRISCV64Conditional

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- Execute the common update and stop just before restoring saved registers. -/
theorem install_before_restore {p : Placement} {s initial : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (start : UpdateRegisters p initial base i s) (fit : i < 16) :
    ∃ trace t, Replay base (link initial) s trace t ∧ Cursor p initial base 77 t ∧ SpillIntact p initial t ∧
      trace = ((prepareTrace initial base ++ lengthStoresTrace initial base i) ++
        (keyCopyTrace initial base i ++ valueCopyTrace initial base i)) ++
        [observation initial base 74,observation initial base 75] := by
  obtain ⟨a,u,prepare,ready,_,_,shapeA⟩ := lengths_ready_public entry start fit
  obtain ⟨b,mid,v,payload,at74,spills,_,_,_,_,_,shapeB⟩ := payloads_ready_public entry checked ready fit
  obtain ⟨c,at75⟩ := at74.addAt (j := (75 : SiteIndex)) entry .x10 .zero 0 0 rfl rfl rfl
  obtain ⟨d,at77⟩ := at75.jumpAt (j := (77 : SiteIndex)) entry 4 rfl rfl
  have intact : SpillIntact p initial _ := spills.same rfl
  refine ⟨_,_,((prepare.append payload).append c).append d,at77,intact,?_⟩
  simp only [shapeA,shapeB,List.append_assoc,List.cons_append,List.nil_append,List.singleton_append]
  congr 1 <;> first
    | exact plain_install_event _ _ base 74 (by decide)
    | exact plain_install_event _ _ base 75 (by decide)

/-- Paired valid updates have the same trace all the way back to their callers. -/
theorem install_completed_public {p q : Placement} {s t a b : Machine} {base : Address} {i : Nat}
    (left : Entry p s base) (right : Entry q t base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (pub : SamePublic p q s t) (readyA : UpdateRegisters p s base i a) (readyB : UpdateRegisters q t base i b)
    (fit : i < 16) :
    ∃ trace x y, Replay base (link s) a trace x ∧ x.regs.get? .PC = some (link s) ∧
      Replay base (link t) b trace y ∧ y.regs.get? .PC = some (link t) := by
  obtain ⟨traceA,u,runA,cA,spillA,shapeA⟩ := install_before_restore left checked readyA fit
  obtain ⟨traceB,v,runB,cB,spillB,shapeB⟩ := install_before_restore right checked readyB fit
  have pcA : u.regs.get? .PC = some (restorePC base 0) := by simpa [restorePC,sitePC,siteAt,sites] using cA.pc
  have pcB : v.regs.get? .PC = some (restorePC base 0) := by simpa [restorePC,sitePC,siteAt,sites] using cB.pc
  obtain ⟨x,retA,doneA⟩ := restore_complete_witness left cA.frame pcA cA.stack spillA
  obtain ⟨y,retB,doneB⟩ := restore_complete_witness right cB.frame pcB cB.stack spillB
  have retSame := restore_trace_public (base := base) pub cA.stack cB.stack
  have prefixSame : traceA = traceB := by
    rw [shapeA,shapeB,installation_trace_public pub]
    rw [plain_install_event s t base 74 (by decide),plain_install_event s t base 75 (by decide)]
  refine ⟨_,x,y,runA.append retA,doneA,?_,doneB⟩
  rw [prefixSame,retSame]
  exact runB.append retB


def fullDecisionTrace (s : Machine) (base : Address) (last : Prop) [Decidable last] : List Access :=
  if last then [observation s base 42,observation s base 43]
  else [observation s base 45,observation s base 46]

theorem public_full_decision {p : Placement} {initial s : Machine} {base : Address} {index : Nat}
    (entry : Entry p initial base) (exit : ScanExit p initial base index false s)
    (full : count p initial = capacity) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 2 ∧ trace = fullDecisionTrace initial base (index = count p initial) ∧ Cursor p initial base 76 t ∧
      t.mem = (spillMemory p initial 13).mem ∧
      (∀ a, Readable initial a → ¬(stack initial).Contains a →
        (view p t).byteAt a = (view p initial).byteAt a) := by
  let n := mappedBytes (view p initial) (countAddress initial) 8
  have nNat : n.toNat = 16 := by simpa [n,count,capacity] using full
  by_cases last : index = count p initial
  · have c : Cursor p initial base 42 s := by simpa [finalSite,last] using exit.cursor
    obtain ⟨a,ca⟩ := c.addAt (j := (43 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
    have test : decide ((16#64).toNat ≤ n.toNat) = true := by simp [nNat]
    obtain ⟨b,cb⟩ := ca.orderAt (j := (76 : SiteIndex)) entry .x23 .x17 n 16 false true 104
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,n] using exit.length)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl test rfl
    refine ⟨_,_,a.append b,by rfl,by simp only [fullDecisionTrace,if_pos last,List.singleton_append]; congr 1 <;> first | exact plain_route_event _ _ base 42 (by decide) | exact plain_route_event _ _ base 43 (by decide),cb,?_,?_⟩
    · exact exit.memory
    · exact exit.unchanged
  · have c : Cursor p initial base 45 s := by simpa [finalSite,last] using exit.cursor
    obtain ⟨a,ca⟩ := c.addAt (j := (46 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
    have test : decide ((16#64).toNat ≤ n.toNat) = true := by simp [nNat]
    obtain ⟨b,cb⟩ := ca.orderAt (j := (76 : SiteIndex)) entry .x23 .x17 n 16 false true 96
      (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,n] using exit.length)
      (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl test rfl
    refine ⟨_,_,a.append b,by rfl,by simp only [fullDecisionTrace,if_neg last,List.singleton_append]; congr 1 <;> first | exact plain_route_event _ _ base 45 (by decide) | exact plain_route_event _ _ base 46 (by decide),cb,?_,?_⟩
    · exact exit.memory
    · exact exit.unchanged



theorem failure_completed_public {p q : Placement} {s t a b : Machine} {base : Address} {i : Nat}
    (left : Entry p s base) (right : Entry q t base) (pub : SamePublic p q s t)
    (exitA : ScanExit p s base i false a) (exitB : ScanExit q t base i false b)
    (fullA : count p s = capacity) (fullB : count q t = capacity) :
    ∃ trace x y, Replay base (link s) a trace x ∧ x.regs.get? .PC = some (link s) ∧
      Replay base (link t) b trace y ∧ y.regs.get? .PC = some (link t) := by
  obtain ⟨firstA,u,runA,_,shapeA,cA,memA,_⟩ := public_full_decision left exitA fullA
  obtain ⟨firstB,v,runB,_,shapeB,cB,memB,_⟩ := public_full_decision right exitB fullB
  obtain ⟨oneA,nextA⟩ := cA.addAt (j := (77 : SiteIndex)) left .x10 .zero 0 1 rfl rfl rfl
  obtain ⟨oneB,nextB⟩ := cB.addAt (j := (77 : SiteIndex)) right .x10 .zero 0 1 rfl rfl rfl
  have spillA : SpillIntact p s u := by intro addr _; exact congrArg (fun mem => mem[(p.physical addr).toNat]?) memA
  have spillB : SpillIntact q t v := by intro addr _; exact congrArg (fun mem => mem[(q.physical addr).toNat]?) memB
  have pcA : _ := nextA.pc
  have pcB : _ := nextB.pc
  obtain ⟨x,retA,doneA⟩ := restore_complete_witness left nextA.frame (by simpa [restorePC,sitePC,siteAt,sites] using pcA) nextA.stack (spillA.same rfl)
  obtain ⟨y,retB,doneB⟩ := restore_complete_witness right nextB.frame (by simpa [restorePC,sitePC,siteAt,sites] using pcB) nextB.stack (spillB.same rfl)
  have retSame := restore_trace_public (base := base) pub nextA.stack nextB.stack
  have firstSame : firstA = firstB := by
    rw [shapeA,shapeB,public_count pub]
    unfold fullDecisionTrace
    split <;> simp only [plain_route_event s t base 42 (by decide),plain_route_event s t base 43 (by decide),
      plain_route_event s t base 45 (by decide),plain_route_event s t base 46 (by decide)]
  refine ⟨_,x,y,(runA.append oneA).append retA,doneA,?_,doneB⟩
  rw [firstSame,plain_install_event u v base 76 (by decide),retSame]
  exact (runB.append oneB).append retB


theorem common_completed_public {p q : Placement} {s t : Machine} {base : Address}
    (left : Entry p s base) (right : Entry q t base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (pub : SamePublic p q s t) :
    ∃ trace x y, Completed base s x trace ∧ Completed base t y trace := by
  obtain ⟨firstA,a,runA,shapeA,exitA⟩ := public_scan_from_entry left
  obtain ⟨firstB,b,runB,shapeB,exitB⟩ := public_scan_from_entry right
  have scans := scan_answer_public pub
  have indexSame : insertionIndex (oldEntries p s) (input p s).key =
      insertionIndex (oldEntries q t) (input q t).key := by
    have same := congrArg Prod.fst scans
    simpa [scan_index] using same
  have foundSame : (scan (input p s).key (oldEntries p s)).2 = (scan (input q t).key (oldEntries q t)).2 := congrArg Prod.snd scans
  rw [← indexSame,← foundSame] at exitB
  have firstSame : firstA = firstB := by rw [shapeA,shapeB,scan_entry_trace_public pub]
  have counts := public_count pub
  by_cases success : (scan (input p s).key (oldEntries p s)).2 = true ∨ count p s < capacity
  · have fit : insertionIndex (oldEntries p s) (input p s).key < 16 := by
      rcases success with same | room
      · have h := chosen_found same
        have bound := left.countBound
        simp [capacity] at bound
        omega
      · have h := chosen_bound p s
        simp [capacity] at room
        omega
    have spaceA : (scan (input p s).key (oldEntries p s)).2 = false → count p s < capacity := by
      intro missing
      rcases success with same | room
      · simp [missing] at same
      · exact room
    have spaceB : (scan (input p s).key (oldEntries p s)).2 = false → count q t < capacity := by
      intro missing
      rw [← counts]
      exact spaceA missing
    have withinA := chosen_bound p s
    have withinB : insertionIndex (oldEntries p s) (input p s).key ≤ count q t := by omega
    obtain ⟨resA,u,routeA,readyA,routeShapeA⟩ := reserve_public left checked exitA withinA spaceA
    obtain ⟨resB,v,routeB,readyB,routeShapeB⟩ := reserve_public right checked exitB withinB spaceB
    have routeSame : resA = resB := by rw [routeShapeA,routeShapeB,counts,reserve_trace_public pub]
    obtain ⟨tail,x,y,finishA,pcA,finishB,pcB⟩ := install_completed_public left right checked pub readyA readyB fit
    refine ⟨_,x,y,⟨(runA.append routeA).append finishA,pcA⟩,?_⟩
    rw [firstSame,routeSame]
    exact ⟨(runB.append routeB).append finishB,pcB⟩
  · have missing : (scan (input p s).key (oldEntries p s)).2 = false := by
      cases h : (scan (input p s).key (oldEntries p s)).2 <;> simp_all
    have fullA : count p s = capacity := by have bound := left.countBound; omega
    have fullB : count q t = capacity := by omega
    have falseA : ScanExit p s base (insertionIndex (oldEntries p s) (input p s).key) false a := by simpa [missing] using exitA
    have falseB : ScanExit q t base (insertionIndex (oldEntries p s) (input p s).key) false b := by simpa [missing] using exitB
    obtain ⟨tail,x,y,finishA,pcA,finishB,pcB⟩ := failure_completed_public left right pub falseA falseB fullA fullB
    refine ⟨_,x,y,⟨runA.append finishA,pcA⟩,?_⟩
    rw [firstSame]
    exact ⟨runB.append finishB,pcB⟩

theorem public_trace (checked : Equal Discv5.Copy.RISCV64.requirements) : PublicTraceClaim := by
  intro p q s t base u v a b left right pub runA runB
  obtain ⟨trace,x,y,doneA,doneB⟩ := common_completed_public left right checked pub
  have first := (replay_trace_unique left runA.1 runA.2 doneA.1 doneA.2).1
  have second := (replay_trace_unique right runB.1 runB.2 doneB.1 doneB.2).1
  exact first.trans second.symm

theorem equal (checked : Equal Discv5.Copy.RISCV64.requirements) : Equal requirements :=
  equal_from_public checked (public_trace checked)

end Discv5.EntrySet.RISCV64
