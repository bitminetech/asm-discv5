import Proofs.Discv5ShellNowARM64SystemMemory

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

private theorem instruction_at {machineWords : List (BitVec 32)} {expanded : List Instr}
    (all : machineWords.map decode = expanded.map some) (site : Fin machineWords.length) :
    decode machineWords[site.val] = some expanded[site.val]! := by
  have sizes := congrArg List.length all
  simp only [List.length_map] at sizes
  have e : site.val < expanded.length := sizes ▸ site.isLt
  have equation := congrArg (fun values : List (Option Instr) => values[site.val]?) all
  simp only [List.getElem?_map, List.getElem?_eq_getElem site.isLt, List.getElem?_eq_getElem e,
    Option.map_some] at equation
  simpa only [getElem!_pos, e] using Option.some.inj equation

theorem fetch_at {target : Target} {base start : Address} {m : Memory} {machineWords : List (BitVec 32)}
    {expanded : List Instr} (all : machineWords.map decode = expanded.map some)
    (loaded : Loaded machineWords start m) (site : Fin machineWords.length) :
    (program target base).fetchMem m (sitePC start site.val) = some expanded[site.val]! := by
  obtain ⟨aligned, exec, raw⟩ := loaded site
  have absent : (program target base).externAt? (sitePC start site.val) = none := rfl
  simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false, aligned,
    ne_self_iff_false, exec, Bool.not_true, raw, instruction_at all site]

inductive Segment (target : Target) (base api stop : Address) (c : Completion) :
    State → List Observation → State → Prop
  | empty (s : State) : Segment target base api stop c s [] s
  | instruction {s t : State} {ins : Instr} {events : List Observation}
      (running : s.status = .Running) (inside : s.pc ≠ stop) (normal : s.pc ≠ api)
      (inCode : (mainRegion target {s with pc := base}).Contains s.pc ∨
        (importRegion target {s with pc := base}).Contains s.pc)
      (fetched : (program target base).fetchMem s.mem s.pc = some ins)
      (next : Segment target base api stop c ((program target base).evalInst ins s) events t) :
      Segment target base api stop c s (observe ins s :: events) t
  | boundary {s t : State} {events : List Observation}
      (running : s.status = .Running) (inside : s.pc ≠ stop)
      (atAPI : s.pc = api) (args : CallPermitted target s)
      (link : s.readReg64 .lr = resume target base)
      (next : Segment target base api stop c (c.stateFor target s) events t) :
      Segment target base api stop c s (boundaryObservation target s :: events) t

theorem Segment.append {target : Target} {base api stop : Address} {c : Completion} {s t u : State}
    {first last : List Observation} (head : Segment target base api stop c s first t)
    (tail : Segment target base api stop c t last u) :
    Segment target base api stop c s (first ++ last) u := by
  induction head with
  | empty => exact tail
  | instruction running notDone normal inCode fetched _ ih =>
    exact .instruction running notDone normal inCode fetched (ih tail)
  | boundary running notDone atAPI args link _ ih =>
    exact .boundary running notDone atAPI args link (ih tail)

theorem Segment.finish {target : Target} {base api stop : Address} {c : Completion} {s t : State}
    {events : List Observation} (done : Segment target base api stop c s events t)
    (atReturn : t.pc = stop) : Returned target base api stop c s events t := by
  induction done with
  | empty => exact .done atReturn
  | instruction running inside normal inCode fetched _ ih =>
    exact .instruction running inside normal inCode fetched (ih atReturn)
  | boundary running inside atAPI args link _ ih =>
    exact .boundary running inside atAPI args link (ih atReturn)

theorem Returned.unique {target : Target} {base api stop : Address} {c : Completion} {s t u : State}
    {events other : List Observation} (a : Returned target base api stop c s events t)
    (b : Returned target base api stop c s other u) : t = u ∧ events = other := by
  induction a generalizing u other with
  | done atReturn =>
    cases b with
    | done => exact ⟨rfl, rfl⟩
    | instruction _ inside _ _ _ _ => exact False.elim (inside atReturn)
    | boundary _ inside _ _ _ _ => exact False.elim (inside atReturn)
  | instruction _ notDone ordinary _ fetched _ ih =>
    cases b with
    | done final => exact False.elim (notDone final)
    | instruction _ _ _ _ same rest =>
      rw [fetched] at same
      obtain rfl := Option.some.inj same
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩
    | boundary _ _ atAPI _ _ _ => exact False.elim (ordinary atAPI)
  | boundary _ notDone atAPI _ _ _ ih =>
    cases b with
    | done final => exact False.elim (notDone final)
    | instruction _ _ ordinary _ _ _ => exact False.elim (ordinary atAPI)
    | boundary _ _ _ _ _ step =>
      obtain ⟨rfl,rfl⟩ := ih step
      exact ⟨rfl,rfl⟩

theorem main_step {target : Target} {api : Address} {s u v : State} {c : Completion}
    (entry : Entry target api s) (site : Fin (words target).length)
    (atSite : u.pc = sitePC s.pc site.val) (live : u.status = .Running) (frame : Frame s u.mem target)
    (effect : (program target s.pc).evalInst (instructions target)[site.val]! u = v) :
    Segment target s.pc api (continuation s) c u [observe (instructions target)[site.val]! u] v := by
  have address : (mainRegion target s).Contains u.pc := by
    have bound : 4 * site.val < (image target).length := by
      rw [image_length]
      have := site.isLt
      omega
    rw [atSite]
    exact offset_in entry.mainValid bound
  have returned : u.pc ≠ continuation s := fun same => entry.continuationOutside.1 (same ▸ address)
  have runtime : u.pc ≠ api := fun same => entry.apiOutside.1 (same ▸ address)
  have opcode := fetch_at (target := target) (base := s.pc) (decoded target) (main_loaded entry frame) site
  rw [← atSite] at opcode
  exact .instruction live returned runtime (.inl address) opcode (effect ▸ .empty _)

theorem thunk_step {target : Target} {api : Address} {s u v : State} {c : Completion}
    (entry : Entry target api s) (site : Fin (importWords target).length)
    (atSite : u.pc = sitePC (importPC target s.pc) site.val) (live : u.status = .Running)
    (frame : Frame s u.mem target)
    (effect : (program target s.pc).evalInst (importInstructions target)[site.val]! u = v) :
    Segment target s.pc api (continuation s) c u [observe (importInstructions target)[site.val]! u] v := by
  have address : (importRegion target s).Contains u.pc := by
    have length : (importWords target).length = 3 := by cases target <;> decide +kernel
    have lt : site.val < 3 := Nat.lt_of_lt_of_le site.isLt (Nat.le_of_eq length)
    have bound : 4 * site.val < 12 := by omega
    rw [atSite]
    exact offset_in entry.importValid bound
  have returned : u.pc ≠ continuation s := fun same => entry.continuationOutside.2.1 (same ▸ address)
  have runtime : u.pc ≠ api := fun same => entry.apiOutside.2 (same ▸ address)
  have opcode := fetch_at (target := target) (base := s.pc) (import_decoded target) (thunk_loaded entry frame) site
  rw [← atSite] at opcode
  exact .instruction live returned runtime (.inr address) opcode (effect ▸ .empty _)

end Discv5.ShellNow.ARM64.System
