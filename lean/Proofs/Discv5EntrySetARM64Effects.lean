import Proofs.Discv5EntrySetARM64Run
import Proofs.Discv5CopyARM64Trace

namespace Discv5.EntrySet.ARM64
open Arm64 Discv5.Baseline

def otherState (s : State) := (s.vregs, s.tpidrEl0, s.fpsr, s.brk, s.fs, s.oracleIdx, s.exclFails, s.trace)

private def ordinary : Instr → Bool
  | .ldr .. | .str .. | .ldp .. | .stp .. | .addSubImm .. | .addSubShift .. |
    .logicalShift .. | .moveWide .. | .dataProc3 .. | .b .. | .bl .. | .bCond .. |
    .cbz .. | .ret .. => true
  | _ => false

private theorem other_reg (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    otherState (s.writeReg w r v) = otherState s := rfl

private theorem other_advance (s : State) : otherState s.advancePC = otherState s := rfl

set_option linter.unusedSimpArgs false in
private theorem other_instruction (p : Program) (s : State) (i : Instr) (allowed : ordinary i = true) :
    otherState (p.evalInst i s) = otherState s := by
  cases i <;> simp only [ordinary, Bool.false_eq_true] at allowed
  all_goals
    simp only [Program.evalInst, execInstWithSvc, execLdr, execStr, execLdp, execStp, execAddSubImm,
      execAddSubShift, execLogicalShift, execMoveWide, execDataProc3, other_advance, other_reg]
    repeat' first | rfl | split

private theorem copy_observe_instruction (s : State) (i : Instr) :
    (Discv5.Copy.ARM64.observe s i).instruction = i := by
  unfold Discv5.Copy.ARM64.observe
  split <;> rfl

private theorem own_ordinary : ∀ i : Site, ordinary instructions[i.val]! = true := by decide
private theorem copy_ordinary :
    ∀ i : Fin 12, ordinary Discv5.Copy.ARM64.instructions[i.val]! = true := by decide

private theorem copy_other {base ret : Address} {s t : State} {events : List Discv5.Copy.ARM64.Observation}
    (run : Discv5.Copy.ARM64.Replay base ret s events t)
    (allowed : ∀ e ∈ events, Discv5.Copy.ARM64.AtSite base e) : otherState t = otherState s := by
  induction run with
  | done => rfl
  | @next s t i events _ _ _ _ ih =>
    obtain ⟨site, _, opcode⟩ := allowed (Discv5.Copy.ARM64.observe s i) (List.mem_cons_self ..)
    have op : i = Discv5.Copy.ARM64.instructions[site.val]! := (copy_observe_instruction s i).symm.trans opcode
    have supported : ordinary i = true := by rw [op]; exact copy_ordinary site
    exact (ih (fun e h => allowed e (List.mem_cons_of_mem _ h))).trans (other_instruction _ _ _ supported)

def CopySites (base : Address) (events : List Event) : Prop :=
  ∀ e, Event.copy e ∈ events → Discv5.Copy.ARM64.AtSite (copyPC base) e

theorem replay_other {base ret : Address} {s t : State} {events : List Event}
    (run : Replay base ret s events t) (allowed : CopySites base events) : otherState t = otherState s := by
  induction run with
  | done => rfl
  | next site _ _ _ _ _ ih =>
    exact (ih (fun e h => allowed e (List.mem_cons_of_mem _ h))).trans
      (other_instruction _ _ _ (own_ordinary site))
  | @copy s u t events copied _ _ pc _ native _ ih =>
    have sub : ∀ e ∈ copied, Discv5.Copy.ARM64.AtSite s.pc e := by
      intro e he
      rw [pc]
      exact allowed e (List.mem_append_left _ (List.mem_map_of_mem he))
    exact (ih (fun e h => allowed e (List.mem_append_right _ h))).trans (copy_other native.1 sub)

private theorem CopySites.append {base : Address} {a b : List Event}
    (left : CopySites base a) (right : CopySites base b) : CopySites base (a ++ b) := by
  intro e seen
  exact (List.mem_append.mp seen).elim (left e) (right e)

private theorem CopySites.cons {base : Address} (a : Discv5.Bucket.ARM64.Access) {xs : List Event}
    (rest : CopySites base xs) : CopySites base (.caller a :: xs) := by
  intro e seen
  rcases List.mem_cons.mp seen with h | h
  · cases h
  · exact rest e h

private theorem CopySites.nil (base : Address) : CopySites base [] := fun _ h => by cases h

private theorem only_caller {α : Type} (base : Address) (as : List α)
    (obs : α → Discv5.Bucket.ARM64.Access) :
    CopySites base (as.map fun a => .caller (obs a)) := by
  intro e he
  obtain ⟨_, _, h⟩ := List.mem_map.mp he
  cases h

private theorem marks (s : State) (sites : List Site) : CopySites s.pc (sites.map (marked s)) :=
  only_caller s.pc sites (fun i => ⟨sitePC s.pc i, none, none⟩)

private theorem sites_of_call (s : State) (src dst : Address) (n : Nat) :
    CopySites s.pc ((Discv5.Copy.ARM64.callTrace (copyPC s.pc) dst src n).map Event.copy) := by
  intro e he
  obtain ⟨other, inCall, h⟩ := List.mem_map.mp he
  cases h
  exact (Discv5.Copy.ARM64.callFacts inCall).1

private theorem sites_of_key (s : State) (a b : Address) (l r : List UInt8) (i n : Nat) :
    CopySites s.pc (keyRetirement s a b l r i n) := by
  induction n generalizing i with
  | zero => unfold keyRetirement; split <;> exact marks s _
  | succ n ih =>
    simp only [keyRetirement, List.append_assoc]
    apply CopySites.append (marks s _)
    apply CopySites.append
    · unfold byteCompareEvents
      apply CopySites.append
      · exact .cons _ (.cons _ (.cons _ (.cons _ (.nil s.pc))))
      · split
        · exact .nil s.pc
        · exact .cons _ (.nil s.pc)
    · split
      · exact .cons _ (.cons _ (ih _))
      · exact .nil s.pc

private theorem sites_of_table (s : State) (key : List UInt8) (i : Nat) (keys : List (List UInt8)) :
    CopySites s.pc (tableRetirement s key i keys) := by
  induction keys generalizing i with
  | nil => exact .cons _ (.cons _ (.nil s.pc))
  | cons x xs ih =>
    simp only [tableRetirement, List.append_assoc]
    apply CopySites.append (.cons _ (.cons _ (.nil s.pc)))
    apply CopySites.append (marks s [16,17,18,19])
    apply CopySites.append (.cons _ (.cons _ (.cons _ (.nil s.pc))))
    apply CopySites.append (sites_of_key s _ _ _ _ _ _)
    split
    · exact .cons _ (.cons _ (ih _))
    · exact .nil s.pc

private theorem sites_of_shift (s : State) (top n : Nat) : CopySites s.pc (shiftRetirement s top n) := by
  induction n generalizing top with
  | zero => exact .cons _ (.cons _ (.nil s.pc))
  | succ n ih =>
    simp only [shiftRetirement, List.append_assoc]
    exact .append (marks s _) (.append (sites_of_call s _ _ _) (.cons _ (.cons _ (ih _))))

private theorem sites_of_place (s : State) (i : Nat) :
    CopySites s.pc (placeRetirement s i) := by
  simp only [placeRetirement, installTrace, List.append_assoc]
  apply CopySites.append (marks s [57,58,59,60])
  apply CopySites.append (.cons _ (.cons _ (.nil s.pc)))
  apply CopySites.append (marks s [63,64,65,66])
  apply CopySites.append (sites_of_call s _ _ _)
  exact .append (marks s [67,68,69,70]) (sites_of_call s _ _ _)

theorem retirement_copy_sites (s : State) (o : Outcome) :
    CopySites s.pc (bodyRetirement s o ++ finalRetirement s o) := by
  apply CopySites.append
  · unfold bodyRetirement scanRetirement prepareTrace
    simp only [List.append_assoc]
    apply CopySites.append (only_caller s.pc _ id)
    apply CopySites.append (marks s _)
    apply CopySites.cons _
    apply CopySites.cons _
    apply CopySites.append (sites_of_table s _ _ _)
    cases o with
    | full =>
      change CopySites s.pc (if chosen s = count s then [38,39].map (marked s) else [41,42].map (marked s))
      split <;> exact marks s _
    | replaced => exact sites_of_place s _
    | inserted =>
      apply CopySites.append
      · unfold reserveRetirement
        split
        · exact marks s _
        · exact .append (marks s _) (sites_of_shift s _ _)
      · exact .cons _ (.cons _ (sites_of_place s _))
  · unfold finalRetirement
    apply CopySites.append
    · split
      · exact .cons _ (.nil s.pc)
      · exact .cons _ (.cons _ (.nil s.pc))
    · exact only_caller s.pc _ id

end Discv5.EntrySet.ARM64
