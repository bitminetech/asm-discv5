import Proofs.Discv5IPLANARM64Concurrency

namespace Discv5.IPLAN.ARM64
open Arm64

theorem AtSite.member {base : Addr} {event : Observation} (site : AtSite base event) :
    event.instruction ∈ instructions := by
  obtain ⟨i, _, expected⟩ := site
  rw [expected, getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)]
  exact List.getElem_mem (by exact i.isLt)

private theorem instruction_at_pc {base : Addr} {a b : Observation}
    (left : AtSite base a) (right : AtSite base b) (pc : a.pc = b.pc) :
    a.instruction = b.instruction := by
  obtain ⟨i, ai, aiInst⟩ := left
  obtain ⟨j, bj, bjInst⟩ := right
  have position := BitVec.add_right_inj base |>.mp (ai.symm.trans (pc.trans bj))
  have offset := congrArg BitVec.toNat position
  have fi : 4 * i.val < 2 ^ 64 := by have h := i.isLt; omega
  have fj : 4 * j.val < 2 ^ 64 := by have h := j.isLt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fi, Nat.mod_eq_of_lt fj] at offset
  have same : i = j := Fin.ext (by omega)
  rw [aiInst, bjInst, same]

private def hasRead : Instr → Bool
  | .ldr .. => true
  | _ => false

private def ReadShape (event : Observation) := event.read.isSome = hasRead event.instruction

private theorem observe_read_shape (s : State) (i : Instr) : ReadShape (observe s i) := by
  cases i <;> rfl

theorem Replay.read_shape {base stop : Addr} {s t : State} {trace : List Observation}
    (run : Replay base stop s trace t) :
    ∀ event ∈ trace, ReadShape event := by
  induction run with
  | done => intro event member; contradiction
  | next _ _ _ _ ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | h
    · exact observe_read_shape _ _
    · exact ih _ h

theorem records_eq {base : Addr} {left right : List Observation}
    (sitesLeft : ∀ event ∈ left, AtSite base event) (sitesRight : ∀ event ∈ right, AtSite base event)
    (shapeLeft : ∀ event ∈ left, ReadShape event) (shapeRight : ∀ event ∈ right, ReadShape event)
    (pcs : left.map Observation.pc = right.map Observation.pc)
    (reads : left.filterMap Observation.read = right.filterMap Observation.read) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons a left ih =>
    cases right with
    | nil => simp at pcs
    | cons b right =>
      obtain ⟨pc, restPCs⟩ := List.cons.inj pcs
      have instr := instruction_at_pc (sitesLeft _ List.mem_cons_self) (sitesRight _ List.mem_cons_self) pc
      have yes := shapeLeft _ List.mem_cons_self
      have no := shapeRight _ List.mem_cons_self
      have readShape : a.read.isSome = b.read.isSome := by
        unfold ReadShape at yes no
        rw [instr] at yes
        exact yes.trans no.symm
      have agree : a.read = b.read ∧ left.filterMap Observation.read = right.filterMap Observation.read := by
        cases ha : a.read <;> cases hb : b.read
        all_goals simp only [ha, hb, Option.isSome_none, Option.isSome_some] at readShape
        · exact ⟨rfl, by simpa only [List.filterMap_cons, ha, hb] using reads⟩
        · contradiction
        · contradiction
        · simp only [List.filterMap_cons, ha, hb] at reads
          obtain ⟨eq, rest⟩ := List.cons.inj reads
          exact ⟨congrArg some eq, rest⟩
      have head : a = b := by
        have readEqual := agree.1
        cases a
        cases b
        cases pc
        cases instr
        cases readEqual
        rfl
      have rest := ih (fun e h => sitesLeft e (List.mem_cons_of_mem _ h))
        (fun e h => sitesRight e (List.mem_cons_of_mem _ h))
        (fun e h => shapeLeft e (List.mem_cons_of_mem _ h))
        (fun e h => shapeRight e (List.mem_cons_of_mem _ h)) restPCs agree.2
      rw [head, rest]

theorem native_first_unique {base stop : Addr} {s t u : State} {trace : List Observation}
    (run : Replay base stop s trace t) (returned : t.pc = stop)
    (other : StepsUntil (program base) (fun st => st.pc = stop) s u) (atLink : u.pc = stop) :
    u = t := by
  induction run generalizing u with
  | done =>
    cases other with
    | refl => rfl
    | step before _ _ => exact False.elim (before returned)
  | @next current _ i _ _ before fetched _ ih =>
    cases other with
    | refl => exact False.elim (before atLink)
    | step _ transition suffix =>
      have unhooked : (program base).externAt? current.pc = none := rfl
      cases transition with
      | exec _ fetched' =>
        cases Option.some.inj (fetched.symm.trans fetched')
        exact ih returned suffix atLink
      | halt_unmapped _ absent _ => simp [fetched] at absent
      | extern _ hook _ _ => simp [unhooked] at hook
      | extern_fault _ hook _ => simp [unhooked] at hook

end Discv5.IPLAN.ARM64
