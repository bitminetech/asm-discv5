import Requirements.Discv5ShellCloseARM64MacOS
import Proofs.Discv5ShellNowARM64SystemReplay

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)

theorem Prefix.append {base stop : Address} {loader : Loader} {regs : Registers} {c : Completion}
    {s t u : State} {first last : List Observation}
    (a : Prefix base stop loader regs c s first t) (b : Prefix base stop loader regs c t last u) :
    Prefix base stop loader regs c s (first ++ last) u := by
  induction a with
  | empty => exact b
  | next step _ ih => exact .next step (ih b)

theorem Step.beforeReturn {base stop : Address} {loader : Loader} {regs : Registers} {c : Completion}
    {s t : State} {event : Observation} (step : Step base stop loader regs c s event t) : s.pc ≠ stop := by
  cases step <;> assumption

private theorem notBoundary {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (pc : Address)
    (inside : ∃ r ∈ codeRegions s.pc, r.Contains pc) :
    pc ≠ loader.closeAPI ∧ pc ≠ loader.binderAPI := by
  obtain ⟨r, member, covers⟩ := inside
  refine ⟨?_, ?_⟩
  · intro equal
    exact (entry.executableReturns loader.closeAPI (by simp)).2.2 r member (equal ▸ covers)
  · intro equal
    exact (entry.executableReturns loader.binderAPI (by simp)).2.2 r member (equal ▸ covers)

private theorem distinctImports {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) : loader.binderAPI ≠ loader.closeAPI := by
  have apart := entry.separateReturns
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at apart
  exact Ne.symm apart.2.1

theorem Step.unique {loader : Loader} {owned : Option Socket} {table : DescriptorTable} {regs : Registers}
    {c : Completion} {s u t v : State} {a b : Observation} (entry : Entry loader owned table s)
    (left : Step s.pc (continuation s) loader regs c u a t)
    (right : Step s.pc (continuation s) loader regs c u b v) : a = b ∧ t = v := by
  cases left with
  | instruction live before code fetched =>
    obtain ⟨notClose, notBinder⟩ := notBoundary entry u.pc code
    cases right with
    | instruction _ _ _ actual =>
      have same := Option.some.inj (fetched.symm.trans actual)
      subst same
      exact ⟨rfl, rfl⟩
    | bind _ _ binder _ => exact False.elim (notBinder binder)
    | close _ _ close _ => exact False.elim (notClose close)
  | bind _ _ atBinder _ =>
    cases right with
    | instruction _ _ code _ => exact False.elim ((notBoundary entry u.pc code).2 atBinder)
    | bind => exact ⟨rfl, rfl⟩
    | close _ _ atClose _ => exact False.elim (distinctImports entry (atBinder.symm.trans atClose))
  | close _ _ atClose _ =>
    cases right with
    | instruction _ _ code _ => exact False.elim ((notBoundary entry u.pc code).1 atClose)
    | bind _ _ atBinder _ => exact False.elim (distinctImports entry (atBinder.symm.trans atClose))
    | close => exact ⟨rfl, rfl⟩

theorem Returned.unique {loader : Loader} {owned : Option Socket} {table : DescriptorTable} {regs : Registers}
    {c : Completion} {s u t v : State} {a b : List Observation} (entry : Entry loader owned table s)
    (left : Returned s.pc (continuation s) loader regs c u a t)
    (right : Returned s.pc (continuation s) loader regs c u b v) : a = b ∧ t = v := by
  obtain ⟨steps, final⟩ := left
  induction steps generalizing b v with
  | empty =>
    rcases right with ⟨steps, _⟩
    cases steps with
    | empty => exact ⟨rfl, rfl⟩
    | next step _ => exact False.elim (step.beforeReturn final)
  | next step tail ih =>
    rcases right with ⟨steps, atReturn⟩
    cases steps with
    | empty => exact False.elim (step.beforeReturn atReturn)
    | next other suffix =>
      obtain ⟨rfl, rfl⟩ := step.unique entry other
      obtain ⟨rfl, rfl⟩ := ih ⟨suffix, atReturn⟩ final
      exact ⟨rfl, rfl⟩

theorem fetch_at {base start : Address} {m : Memory} {machineWords : List (BitVec 32)}
    {expanded : List Instr} (all : machineWords.map decode = expanded.map some)
    (loaded : Loaded machineWords start m) (site : Fin machineWords.length) :
    (program base).fetchMem m (sitePC start site.val) = some expanded[site.val]! := by
  exact Discv5.ShellNow.ARM64.System.fetch_at (target := .macos) all loaded site

theorem execute_at {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u v : State}
    {start : Address} {machineWords : List (BitVec 32)} {expanded : List Instr}
    (entry : Entry loader owned table s) (loaded : Loaded machineWords start u.mem)
    (decoded : machineWords.map decode = expanded.map some) (site : Fin machineWords.length)
    (pc : u.pc = sitePC start site.val) (live : u.status = .Running)
    (inside : ∃ r ∈ codeRegions s.pc, r.Contains u.pc)
    (effect : (program s.pc).evalInst expanded[site.val]! u = v) :
    Prefix s.pc (continuation s) loader regs c u [observe u expanded[site.val]!] v := by
  have fetch := fetch_at (base := s.pc) decoded loaded site
  rw [← pc] at fetch
  obtain ⟨r, member, covered⟩ := inside
  have before : u.pc ≠ continuation s := by
    intro equal
    exact (entry.executableReturns (continuation s) (by simp)).2.2 r member (equal ▸ covered)
  exact .next (.instruction live before ⟨r, member, covered⟩ fetch) (effect ▸ .empty _)

end Discv5.ShellClose.ARM64.MacOS
