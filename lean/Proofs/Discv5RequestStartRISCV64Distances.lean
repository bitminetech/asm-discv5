import Proofs.Discv5RequestStartRISCV64Kind

namespace Discv5.RequestStart.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite)

def packedTrace (base slot : Address) : List Access :=
  [observe (sitePC base 53) (siteAt 53) (slot+136#64),
   observe (sitePC base 54) (siteAt 54) (slot+140#64),
   mark base 55,
   observe (sitePC base 56) (siteAt 56) (slot+144#64)]

def packed (p : Placement) (base slot count dist : Address) (s : Machine) :=
  let t := stored8 p base 53 s (slot+136#64) count
  let u := stored32 p base 54 t (slot+140#64) dist
  let v := advanceData u (sitePC base 56) .x5 (dist >>> 32)
  let w := stored16 p base 56 v (slot+144#64) (dist >>> 32)
  w

def packedGrants (p : Placement) (base stop slot count dist : Address) (s : Machine) : Prop :=
  let t := stored8 p base 53 s (slot+136#64) count
  let u := stored32 p base 54 t (slot+140#64) dist
  let v := advanceData u (sitePC base 56) .x5 (dist >>> 32)
  Ready p s base stop ∧
  OrdinaryWrite (put s .nextPC (fallPC base 53)) (slot+136#64) (p.physical (slot+136#64)) 1 ∧
  Ready p t base stop ∧
  OrdinaryWrite (put t .nextPC (fallPC base 54)) (slot+140#64) (p.physical (slot+140#64)) 4 ∧
  Ready p u base stop ∧
  Ready p v base stop ∧
  OrdinaryWrite (put v .nextPC (fallPC base 56)) (slot+144#64) (p.physical (slot+144#64)) 2

theorem packed_run {p : Placement} {s : Machine} {base stop slot count dist : Address}
    (pc : s.regs.get? .PC = some (sitePC base 53))
    (dst : s.regs.get? .x21 = some slot)
    (arg_count : s.regs.get? .x19 = some count)
    (arg_dist : s.regs.get? .x20 = some dist)
    (grants : packedGrants p base stop slot count dist s)
    (align1 : (slot+140#64).toNat % 4 = 0)
    (align3 : (slot+144#64).toNat % 2 = 0) :
    BodyReplay base stop s (packedTrace base slot) (packed p base slot count dist s) := by
  let t := stored8 p base 53 s (slot+136#64) count
  let u := stored32 p base 54 t (slot+140#64) dist
  let v := advanceData u (sitePC base 56) .x5 (dist >>> 32)
  let w := stored16 p base 56 v (slot+144#64) (dist >>> 32)
  obtain ⟨g0,w0,g1,w1,g2,g3,w3⟩ := grants
  have src0 : s.regs.get? .x19 = some count := by
    exact arg_count
  have dst0 : s.regs.get? .x21 = some slot := by
    exact dst
  have r0 : BodyReplay base stop s [observe (sitePC base 53) (siteAt 53) (slot+136#64)] t := by
    have addr : effectiveAddress s (siteAt 53) = slot+136#64 := by
      change (s.regs.get? .x21).getD 0 + 136#64 = _
      rw [dst0]
      rfl
    have path := store8 (show Ready p s base stop from g0) 53 pc (.Regidx 19) 136 slot count rfl dst0 src0 w0
    rw [observed,addr] at path
    exact path
  have pc1 : t.regs.get? .PC = some (sitePC base 54) :=
    (read_put _ _ _).trans (congrArg some (pc_add base 53 54 _ rfl))
  have src1 : t.regs.get? .x20 = some dist := by
    change (put (put s .nextPC (fallPC base 53)) .PC (fallPC base 53)).regs.get? .x20 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact arg_dist
  have dst1 : t.regs.get? .x21 = some slot := by
    change (put (put s .nextPC (fallPC base 53)) .PC (fallPC base 53)).regs.get? .x21 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact dst
  have r1 : BodyReplay base stop t [observe (sitePC base 54) (siteAt 54) (slot+140#64)] u := by
    have addr : effectiveAddress t (siteAt 54) = slot+140#64 := by
      change (t.regs.get? .x21).getD 0 + 140#64 = _
      rw [dst1]
      rfl
    have path := store32 (show Ready p t base stop from g1) 54 pc1 (.Regidx 20) 140 slot dist rfl dst1 src1 w1 align1
    rw [observed,addr] at path
    exact path
  have pc2 : u.regs.get? .PC = some (sitePC base 55) :=
    (read_put _ _ _).trans (congrArg some (pc_add base 54 55 _ rfl))
  have src2 : u.regs.get? .x20 = some dist := by
    change (put (put t .nextPC (fallPC base 54)) .PC (fallPC base 54)).regs.get? .x20 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (put (put s .nextPC (fallPC base 53)) .PC (fallPC base 53)).regs.get? .x20 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact arg_dist
  have r2 : BodyReplay base stop u [mark base 55] v := by
    let prep := put u .nextPC (fallPC base 55)
    have known : prep.regs.get? .x20 = some dist :=
      (read_put_other _ _ _ _ (by decide)).trans src2
    have read : (rX_bits (.Regidx 20)).run prep = .ok dist prep := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read prep .x20 dist known]
    have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 55).scalar).run prep =
        .ok (.Retire_Success ()) (put prep .x5 (dist >>> 32)) := by
      change (execute_SHIFTIOP 32 (.Regidx 20) (.Regidx 5) .SRLI).run prep = _
      simp only [execute_SHIFTIOP,run_bind,read,run_pure]
      rfl
    have path := retire_at (show Ready p u base stop from g2) 55 pc2 effect
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    unfold prep fallPC at path
    rw [pc_add _ 55 56 _ rfl] at path
    exact path
  have pc3 : v.regs.get? .PC = some (sitePC base 56) :=
    read_put _ _ _
  have src3 : v.regs.get? .x5 = some (dist >>> 32) := by
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have dst3 : v.regs.get? .x21 = some slot := by
    change (advanceData u (sitePC base 56) .x5 (dist >>> 32)).regs.get? .x21 = _
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    change (put (put t .nextPC (fallPC base 54)) .PC (fallPC base 54)).regs.get? .x21 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (put (put s .nextPC (fallPC base 53)) .PC (fallPC base 53)).regs.get? .x21 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact dst
  have r3 : BodyReplay base stop v [observe (sitePC base 56) (siteAt 56) (slot+144#64)] w := by
    have addr : effectiveAddress v (siteAt 56) = slot+144#64 := by
      change (v.regs.get? .x21).getD 0 + 144#64 = _
      rw [dst3]
      rfl
    have path := store16 (show Ready p v base stop from g3) 56 pc3 (.Regidx 5) 144 slot (dist >>> 32) rfl dst3 src3 w3 align3
    rw [observed,addr] at path
    exact path
  exact r0.append (r1.append (r2.append (r3)))

end Discv5.RequestStart.RISCV64
