import Proofs.Discv5NodeAddRISCV64FitsLeafEffects

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.SetEndpoint.RISCV64 (regNumber)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

inductive FitsBodySite (site : Site) : Prop where
  | lanCandidate : site.offset = 90 → site.encoding.width = 4 →
      site.scalar = .JAL (-330,.Regidx 1) → FitsBodySite site
  | prefix : site.offset = 182 → site.encoding.width = 4 →
      site.scalar = .JAL (-246,.Regidx 1) → FitsBodySite site
  | lanSlot : site.offset = 208 → site.encoding.width = 4 →
      site.scalar = .JAL (-448,.Regidx 1) → FitsBodySite site
  | return_ : site.offset = 308 → site.encoding.width = 2 →
      site.scalar = .JALR (0,.Regidx 1,.Regidx 0) → FitsBodySite site
  | scalar : (match site.scalar with | .JAL _ | .JALR _ => false | _ => true) = true → FitsBodySite site

theorem fits_body_site {site : Site} (member : site ∈ Discv5.IPFits.RISCV64.sites) : FitsBodySite site := by
  simp only [Discv5.IPFits.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact .scalar rfl
    | exact .lanCandidate rfl rfl rfl
    | exact .prefix rfl rfl rfl
    | exact .lanSlot rfl rfl rfl
    | exact .return_ rfl rfl rfl

theorem fits_body_successor {site : Site} (member : site ∈ Discv5.IPFits.RISCV64.sites)
    (body : 40 ≤ site.offset) {next : Nat} (edge : next ∈ fitsSuccessors site) : 40 ≤ next := by
  have checked : Discv5.IPFits.RISCV64.sites.all (fun i =>
    !(decide (40 ≤ i.offset)) || (fitsSuccessors i).all (fun off => decide (40 ≤ off))) = true := by decide +kernel
  have branch := List.all_eq_true.mp checked site member
  simp only [decide_eq_true body,Bool.not_true,Bool.false_or] at branch
  exact decide_eq_true_eq.mp (List.all_eq_true.mp branch next edge)

theorem fits_return_register_edge {site : Site} (member : site ∈ Discv5.IPFits.RISCV64.sites)
    {next : Nat} (edge : next ∈ fitsSuccessors site) (returning : 280 < next) :
    (site.offset = 280 ∧ site.scalar = .LOAD (0,.Regidx 2,.Regidx 1,false,8)) ∨
      (280 < site.offset ∧ ∀ dst, scalarDestination site.scalar = some dst → regNumber dst ≠ 1) := by
  have checked : Discv5.IPFits.RISCV64.sites.all (fun i => (fitsSuccessors i).all (fun off =>
      !(decide (280 < off)) ||
        (i.offset == 280 || (decide (280 < i.offset) &&
          (scalarDestination i.scalar).all (fun r => regNumber r != 1))))) = true := by decide +kernel
  have branch := List.all_eq_true.mp (List.all_eq_true.mp checked site member) next edge
  simp only [decide_eq_true returning,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq,
    Bool.and_eq_true,decide_eq_true_eq] at branch
  rcases branch with restore | after
  · refine .inl ⟨restore,?_⟩
    simp only [Discv5.IPFits.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  · refine .inr ⟨after.1,?_⟩
    intro dst written
    have valid := after.2
    rw [written] at valid
    exact bne_iff_ne.mp valid

end Discv5.NodeAdd.RISCV64
