import Proofs.Discv5PacketEncodeRISCV64Total

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {linked : LinkedImage} {p : Placement} {base stop : Address} {s t : Machine}

def limitReady (s : Machine) (base : Address) := advanceData s (base+110#64) .x17 1280#64

def limitState (linked : LinkedImage) (base : Address) (s : Machine) (total : Address) :=
  branchState (limitReady s base) (sitePC linked base (if 1280#64 < total then 158 else 42))

def limitTrace (linked : LinkedImage) (base : Address) (s : Machine) :=
  [(s,siteAt linked 40),(limitReady s base,siteAt linked 41)]

theorem limit_path (region : RouteReady linked p s base stop) (prior : Routing s t)
    {total : Address}
    (pc : t.regs.get? .PC = some (sitePC linked base 40))
    (size : t.regs.get? .x24 = some total) :
    let u := limitState linked base t total
    BodyReplay linked base stop t (limitTrace linked base t) u ∧
    u.regs.get? .PC = some (sitePC linked base (if 1280#64 < total then 158 else 42)) ∧ Routing s u := by
  let a := limitReady t base
  have pa : Routing s a := .data prior _ .x17 _ (by decide)
  have s40 : BodyReplay linked base stop t [(t,siteAt linked 40)] a := by
    have run := add_register_immediate (region _ prior) 40 pc (.Regidx 0) (.Regidx 17) 1280 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have count : a.regs.get? .x24 = some total := by
    simp [a,limitReady,advanceData,read_put_other,size]
  have bound : a.regs.get? .x17 = some 1280#64 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have s41 := branch_path region pa 41 158 42 (read_put _ _ _) (.Regidx 17) (.Regidx 24) 386 .BLTU
    rfl 1280#64 total bound count _ (unsigned_below _ _) rfl rfl
  simp only [decide_eq_true_eq] at s41
  exact ⟨s40.append s41,read_put _ _ _,.branch pa _⟩

theorem limit_result (linked : LinkedImage) (base : Address) (t : Machine) (total : Address) :
    let u := limitState linked base t total
    u.regs.get? .x24 = t.regs.get? .x24 ∧ u.regs.get? .x23 = t.regs.get? .x23 ∧ u.mem = t.mem := by
  simp [limitState,branchState,limitReady,advanceData,read_put_other]; rfl

end Discv5.PacketEncode.RISCV64
