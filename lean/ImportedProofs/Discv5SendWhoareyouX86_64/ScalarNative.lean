import ImportedProofs.Discv5SendWhoareyouX86_64.Schedule

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64 (decoded_wrapper wrapper_effect)

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def Listed (edges : CallWords) (site : Nat × Instr) : Prop :=
  site.1 ∈ offsets ∧ decode (decodedBytes edges site.1) site.1 = some site.2 ∧
    site.1 + site.2.len ≤ extent

theorem Fragment.listed (fragment : Fragment) (edges : CallWords) (site : Nat × Instr)
    (member : site ∈ fragment.sites.zip fragment.instructions) : Listed edges site := by
  let valid (site : Nat × Instr) : Prop :=
    site.1 ∈ offsets ∧ site.1 ∉ calls ∧ decode archiveTemplate site.1 = some site.2 ∧
      site.1 + site.2.len ≤ extent
  have checked : (fragment.sites.zip fragment.instructions).all (fun site =>
      decide (site.1 ∈ offsets ∧ site.1 ∉ calls ∧ decode archiveTemplate site.1 = some site.2 ∧
        site.1 + site.2.len ≤ extent)) = true := by
    cases fragment <;> decide +kernel
  have h : valid site := of_decide_eq_true (List.all_eq_true.mp checked site member)
  refine ⟨h.1, ?_, h.2.2.2⟩
  rw [decodedBytes, if_neg h.2.1]
  exact h.2.2.1

/-- A scalar fragment retires directly from a resident linked image. Each
retirement preserves the code and all bytes outside the exclusive borrow. -/
theorem ScalarPlan.retires {base copy ctr send : Val} {edges : CallWords}
    {sites : List (Nat × Instr)} {s : Cpu} {events : List Event} {scope : BorrowScope}
    (plan : ScalarPlan base sites s events)
    (listed : ∀ site ∈ sites, Listed edges site)
    (relocation : Relocations base copy ctr send edges)
    (resident : ExactLoaded base edges s.mem)
    (protectedCode : ∀ i < extent, ¬scope.exclusive (base + BitVec.ofNat 64 i))
    (audit : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) :
    let out := sites.foldl (fun cpu site => X86.step site.2 cpu) s
    Retires base edges s events out ∧ ExactLoaded base edges out.mem ∧
      ∀ p, ¬scope.exclusive p → out.mem.read p = s.mem.read p := by
  induction plan with
  | nil => exact ⟨.nil _, resident, fun _ _ => rfl⟩
  | @next off op tail s accesses events pc live observed later ih =>
    obtain ⟨present, decoded, fits⟩ := listed _ List.mem_cons_self
    have fetched := fetch_loaded pc present decoded fits (resident.instruction_bytes relocation)
    have grant := audit _ List.mem_cons_self
    obtain ⟨effect, touches, changed, _⟩ :=
      wrapper_effect (decoded_wrapper decoded) live observed (fun _ _ => rfl)
    have outside (p : Val) (keep : ¬scope.exclusive p) :
        (X86.step op s).mem.read p = s.mem.read p := by
      rw [changed]
      exact effect.frame _ _ (fun byte => keep (grant.2.1 _ (touches _ byte)))
    have nextResident : ExactLoaded base edges (X86.step op s).mem := by
      intro i inside
      exact (outside _ (protectedCode _ inside)).trans (resident i inside)
    obtain ⟨rest, finalResident, finalOutside⟩ :=
      ih (fun site member => listed site (.tail _ member)) nextResident
        (fun e member => audit e (.tail _ member))
    exact ⟨.next live fetched observed rest, finalResident,
      fun p keep => (finalOutside p keep).trans (outside p keep)⟩

theorem ScalarPlan.events {base : Val} {sites : List (Nat × Instr)} {s : Cpu} {events : List Event}
    (plan : ScalarPlan base sites s events) : events = scalarEvents (sites.map Prod.snd) s := by
  induction plan with
  | nil => rfl
  | next _ _ seen _ ih => simp only [List.map_cons, scalarEvents, seen, Option.getD_some, ih]

theorem Fragment.retire (fragment : Fragment) {base copy ctr send : Val}
    {edges : CallWords} {s : Cpu} {scope : BorrowScope}
    (pc : s.rip = base + BitVec.ofNat 64 fragment.sites.head!) (live : s.ms = none)
    (relocation : Relocations base copy ctr send edges) (loaded : ExactLoaded base edges s.mem)
    (protectedCode : ∀ i < extent, ¬scope.exclusive (base + BitVec.ofNat 64 i))
    (grants : ∀ e ∈ scalarEvents fragment.instructions s, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) :
    Retires base edges s (scalarEvents fragment.instructions s) (fragment.run s) ∧
      ExactLoaded base edges (fragment.run s).mem ∧
      ∀ p, ¬scope.exclusive p → (fragment.run s).mem.read p = s.mem.read p := by
  obtain ⟨events, plan⟩ := fragment.scalar_plan base s pc live
  have scheduled := plan.events
  have ops : ((fragment.sites.zip fragment.instructions).map Prod.snd) = fragment.instructions := by
    cases fragment <;> rfl
  rw [ops] at scheduled
  have rights : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
    rw [scheduled]
    exact grants
  have execution :=
    plan.retires (fragment.listed edges) relocation loaded protectedCode rights
  have folded : (fragment.sites.zip fragment.instructions).foldl
      (fun cpu site => X86.step site.2 cpu) s = fragment.run s := by
    have same := List.foldl_map (l := fragment.sites.zip fragment.instructions)
      (f := Prod.snd) (g := fun cpu op => X86.step op cpu) (init := s)
    rw [ops] at same
    exact same.symm
  simp only [scheduled] at execution
  rw [folded] at execution
  exact execution

end Discv5.SendWhoareyou.X86_64
