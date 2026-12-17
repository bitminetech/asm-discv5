import Proofs.Discv5RequestStartRISCV64Narrow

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

def typedTrace (base slot : Address) : List Access :=
  [mark base 43,
   observe (sitePC base 44) (siteAt 44) (slot+124#64),
   observe (sitePC base 45) (siteAt 45) (slot+125#64),
   mark base 46,
   observe (sitePC base 47) (siteAt 47) (slot+126#64),
   mark base 48,
   observe (sitePC base 49) (siteAt 49) (slot+127#64)]

def typed (p : Placement) (base slot kind : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 44) .x5 1
  let u := stored8 p base 44 t (slot+124#64) 1
  let v := stored8 p base 45 u (slot+125#64) kind
  let w := advanceData v (sitePC base 47) .x5 (kind >>> 8)
  let x := stored8 p base 47 w (slot+126#64) (kind >>> 8)
  let y := advanceData x (sitePC base 49) .x5 (kind >>> 16)
  let z := stored8 p base 49 y (slot+127#64) (kind >>> 16)
  z

def typedGrants (p : Placement) (base stop slot kind : Address) (s : Machine) : Prop :=
  let t := advanceData s (sitePC base 44) .x5 1
  let u := stored8 p base 44 t (slot+124#64) 1
  let v := stored8 p base 45 u (slot+125#64) kind
  let w := advanceData v (sitePC base 47) .x5 (kind >>> 8)
  let x := stored8 p base 47 w (slot+126#64) (kind >>> 8)
  let y := advanceData x (sitePC base 49) .x5 (kind >>> 16)
  Ready p s base stop ∧
  Ready p t base stop ∧
  OrdinaryWrite (put t .nextPC (fallPC base 44)) (slot+124#64) (p.physical (slot+124#64)) 1 ∧
  Ready p u base stop ∧
  OrdinaryWrite (put u .nextPC (fallPC base 45)) (slot+125#64) (p.physical (slot+125#64)) 1 ∧
  Ready p v base stop ∧
  Ready p w base stop ∧
  OrdinaryWrite (put w .nextPC (fallPC base 47)) (slot+126#64) (p.physical (slot+126#64)) 1 ∧
  Ready p x base stop ∧
  Ready p y base stop ∧
  OrdinaryWrite (put y .nextPC (fallPC base 49)) (slot+127#64) (p.physical (slot+127#64)) 1

theorem typed_run {p : Placement} {s : Machine} {base stop slot kind : Address}
    (pc : s.regs.get? .PC = some (sitePC base 43))
    (dst : s.regs.get? .x21 = some slot)
    (arg_kind : s.regs.get? .x18 = some kind)
    (grants : typedGrants p base stop slot kind s) :
    BodyReplay base stop s (typedTrace base slot) (typed p base slot kind s) := by
  let t := advanceData s (sitePC base 44) .x5 1
  let u := stored8 p base 44 t (slot+124#64) 1
  let v := stored8 p base 45 u (slot+125#64) kind
  let w := advanceData v (sitePC base 47) .x5 (kind >>> 8)
  let x := stored8 p base 47 w (slot+126#64) (kind >>> 8)
  let y := advanceData x (sitePC base 49) .x5 (kind >>> 16)
  let z := stored8 p base 49 y (slot+127#64) (kind >>> 16)
  obtain ⟨g0,g1,w1,g2,w2,g3,g4,w4,g5,g6,w6⟩ := grants
  have r0 : BodyReplay base stop s [mark base 43] t := by
    have run := add_register_immediate (show Ready p s base stop from g0) 43 pc (.Regidx 0) (.Regidx 5) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 43 44 _ rfl] at run
    exact run
  have pc1 : t.regs.get? .PC = some (sitePC base 44) :=
    read_put _ _ _
  have src1 : t.regs.get? .x5 = some 1 := by
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have dst1 : t.regs.get? .x21 = some slot := by
    change (advanceData s (sitePC base 44) .x5 1).regs.get? .x21 = _
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact dst
  have r1 : BodyReplay base stop t [observe (sitePC base 44) (siteAt 44) (slot+124#64)] u := by
    have addr : effectiveAddress t (siteAt 44) = slot+124#64 := by
      change (t.regs.get? .x21).getD 0 + 124#64 = _
      rw [dst1]
      rfl
    have path := store8 (show Ready p t base stop from g1) 44 pc1 (.Regidx 5) 124 slot 1 rfl dst1 src1 w1
    rw [observed,addr] at path
    exact path
  have pc2 : u.regs.get? .PC = some (sitePC base 45) :=
    (read_put _ _ _).trans (congrArg some (pc_add base 44 45 _ rfl))
  have src2 : u.regs.get? .x18 = some kind := by
    change (put (put t .nextPC (fallPC base 44)) .PC (fallPC base 44)).regs.get? .x18 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (advanceData s (sitePC base 44) .x5 1).regs.get? .x18 = _
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_kind
  have dst2 : u.regs.get? .x21 = some slot := by
    change (put (put t .nextPC (fallPC base 44)) .PC (fallPC base 44)).regs.get? .x21 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (advanceData s (sitePC base 44) .x5 1).regs.get? .x21 = _
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact dst
  have r2 : BodyReplay base stop u [observe (sitePC base 45) (siteAt 45) (slot+125#64)] v := by
    have addr : effectiveAddress u (siteAt 45) = slot+125#64 := by
      change (u.regs.get? .x21).getD 0 + 125#64 = _
      rw [dst2]
      rfl
    have path := store8 (show Ready p u base stop from g2) 45 pc2 (.Regidx 18) 125 slot kind rfl dst2 src2 w2
    rw [observed,addr] at path
    exact path
  have pc3 : v.regs.get? .PC = some (sitePC base 46) :=
    (read_put _ _ _).trans (congrArg some (pc_add base 45 46 _ rfl))
  have src3 : v.regs.get? .x18 = some kind := by
    change (put (put u .nextPC (fallPC base 45)) .PC (fallPC base 45)).regs.get? .x18 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (put (put t .nextPC (fallPC base 44)) .PC (fallPC base 44)).regs.get? .x18 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (advanceData s (sitePC base 44) .x5 1).regs.get? .x18 = _
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_kind
  have r3 : BodyReplay base stop v [mark base 46] w := by
    let prep := put v .nextPC (fallPC base 46)
    have known : prep.regs.get? .x18 = some kind :=
      (read_put_other _ _ _ _ (by decide)).trans src3
    have read : (rX_bits (.Regidx 18)).run prep = .ok kind prep := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read prep .x18 kind known]
    have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 46).scalar).run prep =
        .ok (.Retire_Success ()) (put prep .x5 (kind >>> 8)) := by
      change (execute_SHIFTIOP 8 (.Regidx 18) (.Regidx 5) .SRLI).run prep = _
      simp only [execute_SHIFTIOP,run_bind,read,run_pure]
      rfl
    have path := retire_at (show Ready p v base stop from g3) 46 pc3 effect
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    unfold prep fallPC at path
    rw [pc_add _ 46 47 _ rfl] at path
    exact path
  have pc4 : w.regs.get? .PC = some (sitePC base 47) :=
    read_put _ _ _
  have src4 : w.regs.get? .x5 = some (kind >>> 8) := by
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have dst4 : w.regs.get? .x21 = some slot := by
    change (advanceData v (sitePC base 47) .x5 (kind >>> 8)).regs.get? .x21 = _
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    change (put (put u .nextPC (fallPC base 45)) .PC (fallPC base 45)).regs.get? .x21 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (put (put t .nextPC (fallPC base 44)) .PC (fallPC base 44)).regs.get? .x21 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (advanceData s (sitePC base 44) .x5 1).regs.get? .x21 = _
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact dst
  have r4 : BodyReplay base stop w [observe (sitePC base 47) (siteAt 47) (slot+126#64)] x := by
    have addr : effectiveAddress w (siteAt 47) = slot+126#64 := by
      change (w.regs.get? .x21).getD 0 + 126#64 = _
      rw [dst4]
      rfl
    have path := store8 (show Ready p w base stop from g4) 47 pc4 (.Regidx 5) 126 slot (kind >>> 8) rfl dst4 src4 w4
    rw [observed,addr] at path
    exact path
  have pc5 : x.regs.get? .PC = some (sitePC base 48) :=
    (read_put _ _ _).trans (congrArg some (pc_add base 47 48 _ rfl))
  have src5 : x.regs.get? .x18 = some kind := by
    change (put (put w .nextPC (fallPC base 47)) .PC (fallPC base 47)).regs.get? .x18 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (advanceData v (sitePC base 47) .x5 (kind >>> 8)).regs.get? .x18 = _
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    change (put (put u .nextPC (fallPC base 45)) .PC (fallPC base 45)).regs.get? .x18 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (put (put t .nextPC (fallPC base 44)) .PC (fallPC base 44)).regs.get? .x18 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (advanceData s (sitePC base 44) .x5 1).regs.get? .x18 = _
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_kind
  have r5 : BodyReplay base stop x [mark base 48] y := by
    let prep := put x .nextPC (fallPC base 48)
    have known : prep.regs.get? .x18 = some kind :=
      (read_put_other _ _ _ _ (by decide)).trans src5
    have read : (rX_bits (.Regidx 18)).run prep = .ok kind prep := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read prep .x18 kind known]
    have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 48).scalar).run prep =
        .ok (.Retire_Success ()) (put prep .x5 (kind >>> 16)) := by
      change (execute_SHIFTIOP 16 (.Regidx 18) (.Regidx 5) .SRLI).run prep = _
      simp only [execute_SHIFTIOP,run_bind,read,run_pure]
      rfl
    have path := retire_at (show Ready p x base stop from g5) 48 pc5 effect
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    unfold prep fallPC at path
    rw [pc_add _ 48 49 _ rfl] at path
    exact path
  have pc6 : y.regs.get? .PC = some (sitePC base 49) :=
    read_put _ _ _
  have src6 : y.regs.get? .x5 = some (kind >>> 16) := by
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have dst6 : y.regs.get? .x21 = some slot := by
    change (advanceData x (sitePC base 49) .x5 (kind >>> 16)).regs.get? .x21 = _
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    change (put (put w .nextPC (fallPC base 47)) .PC (fallPC base 47)).regs.get? .x21 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (advanceData v (sitePC base 47) .x5 (kind >>> 8)).regs.get? .x21 = _
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    change (put (put u .nextPC (fallPC base 45)) .PC (fallPC base 45)).regs.get? .x21 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (put (put t .nextPC (fallPC base 44)) .PC (fallPC base 44)).regs.get? .x21 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    change (advanceData s (sitePC base 44) .x5 1).regs.get? .x21 = _
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact dst
  have r6 : BodyReplay base stop y [observe (sitePC base 49) (siteAt 49) (slot+127#64)] z := by
    have addr : effectiveAddress y (siteAt 49) = slot+127#64 := by
      change (y.regs.get? .x21).getD 0 + 127#64 = _
      rw [dst6]
      rfl
    have path := store8 (show Ready p y base stop from g6) 49 pc6 (.Regidx 5) 127 slot (kind >>> 16) rfl dst6 src6 w6
    rw [observed,addr] at path
    exact path
  exact r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6))))))

end Discv5.RequestStart.RISCV64
