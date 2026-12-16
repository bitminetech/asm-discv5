import Proofs.Discv5PacketEncodeRISCV64Width

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Bucket.RISCV64 (put_replace)

private theorem jump_zero {t : Machine} (region : RouteReady linked p t base stop) (prior : Routing t s)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC linked base i))
    (imm : BitVec 21) (op : (siteAt linked i).scalar = .JAL (imm,.Regidx 0))
    (aligned : Sail.BitVec.access (sitePC linked base i + imm.signExtend 64) 0 = 0#1) :
    BodyReplay linked base stop s [(s,siteAt linked i)]
      (branchState s (sitePC linked base i + imm.signExtend 64)) := by
  let ready := put s .nextPC (fallPC linked base i)
  let target := sitePC linked base i + imm.signExtend 64
  have pc : ready.regs.get? .PC = some (sitePC linked base i) :=
    (read_put_other _ _ _ _ (by decide)).trans atPC
  have next : ready.regs.get? .nextPC = some (fallPC linked base i) := read_put _ _ _
  have grant := permit_jump ready target aligned (region _ (.next prior _)).compressed
  change (jump_to (sitePC linked base i + sign_extend (m := 64) imm)).run ready = _ at grant
  have zeroWrite (m : Machine) : (wX_bits (.Regidx 0) (fallPC linked base i)).run m = .ok () m := rfl
  have changePC : put ready .nextPC target = put s .nextPC target :=
    put_replace s .nextPC (fallPC linked base i) target
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt linked i).scalar).run ready =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
    rw [op]
    change (execute_JAL imm (.Regidx 0)).run ready = _
    simp only [execute_JAL, get_next_pc, run_bind, run_pure, run_read ready .PC _ pc, run_read ready .nextPC _ next,
      grant, zeroWrite, changePC]
  exact retire_at (region _ prior) i atPC effect (read_put _ _ _)

theorem skip_challenge (region : RouteReady linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 92)) :
    let t := branchState s (sitePC linked base 99)
    BodyReplay linked base stop s [(s,siteAt linked 92)] t ∧
      t.regs.get? .PC = some (sitePC linked base 99) ∧ Routing s t := by
  have edge : sitePC linked base 92 + (20 : BitVec 21).signExtend 64 = sitePC linked base 99 := by
    rw [sitePC,BitVec.add_assoc]; rfl
  have run := jump_zero region .entry 92 pc 20 rfl
    (by rw [edge]; exact site_aligned (region _ .entry) 99)
  rw [edge] at run
  exact ⟨run,read_put _ _ _,.branch .entry _⟩

theorem success_path (region : RouteReady linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 156)) :
    let u := advanceData s (base+494#64) .x10 0#64
    let t := branchState u (sitePC linked base 159)
    BodyReplay linked base stop s [(s,siteAt linked 156),(u,siteAt linked 157)] t ∧
    t.regs.get? .PC = some (sitePC linked base 159) ∧ t.regs.get? .x10 = some 0#64 ∧
    Routing s t := by
  let u := advanceData s (base+494#64) .x10 0#64
  have first : BodyReplay linked base stop s [(s,siteAt linked 156)] u := by
    have run := add_register_immediate (region _ .entry) 156 pc (.Regidx 0) (.Regidx 10) 0 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have prior : Routing s u := .data .entry _ .x10 _ (by decide)
  have edge : sitePC linked base 157 + (4 : BitVec 21).signExtend 64 = sitePC linked base 159 := by
    rw [sitePC,BitVec.add_assoc]; rfl
  have last := jump_zero region prior 157 (read_put _ _ _) 4 rfl
    (by rw [edge]; exact site_aligned (region _ .entry) 159)
  rw [edge] at last
  refine ⟨first.append last,read_put _ _ _,?_,.branch prior _⟩
  simp [branchState,advanceData,read_put_other,read_put]

end Discv5.PacketEncode.RISCV64
