import Proofs.Discv5NodesSendRISCV64Advance

namespace Discv5.NodesSend.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def cell (work lo : Address) := work + 13408#64 + (lo <<< 3)

def readTrace (base work lo : Address) : List Access :=
  [mark base 27,mark base 28,mark base 29,mark base 30,mark base 31,
    observe (sitePC base 32) (siteAt 32) (cell work lo)]

def picked (base work lo value : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 28) .x5 (lo <<< 3)
  let u := advanceData t (sitePC base 29) .x5 ((lo <<< 3) + work)
  let v := advanceData u (sitePC base 30) .x17 12288
  let w := advanceData v (sitePC base 31) .x17 13408
  let z := advanceData w (sitePC base 32) .x17 (cell work lo)
  advanceData z (sitePC base 33) .x11 value

variable {p : Placement} {s : Machine} {base stop work lo value : Address}

theorem read_run (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 27))
    (arg : s.regs.get? .x26 = some work) (idx : s.regs.get? .x9 = some lo)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (cell work lo))
    (word : mappedBytes (view p s) (cell work lo) 8 = value) :
    BodyReplay base stop s (readTrace base work lo) (picked base work lo value s) ∧
      Kept s (picked base work lo value s) := by
  let t := advanceData s (sitePC base 28) .x5 (lo <<< 3)
  let u := advanceData t (sitePC base 29) .x5 ((lo <<< 3) + work)
  let v := advanceData u (sitePC base 30) .x17 12288
  let w := advanceData v (sitePC base 31) .x17 13408
  let z := advanceData w (sitePC base 32) .x17 (cell work lo)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have kw : Kept s w := advance_kept kv _ _ _ rfl
  have kz : Kept s z := advance_kept kw _ _ _ rfl
  have a : BodyReplay base stop s [mark base 27] t := by
    let prep := put s .nextPC (fallPC base 27)
    have known : prep.regs.get? .x9 = some lo := (read_put_other _ _ _ _ (by decide)).trans idx
    have read : (rX_bits (.Regidx 9)).run prep = .ok lo prep := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read prep .x9 lo known]
    have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 27).scalar).run prep =
        .ok (.Retire_Success ()) (put prep .x5 (lo <<< 3)) := by
      change (execute_SHIFTIOP 3 (.Regidx 9) (.Regidx 5) .SLLI).run prep = _
      simp only [execute_SHIFTIOP,run_bind,read,run_pure]
      rfl
    have path := retire_at (region _ (.refl s) rfl) 27 pc effect
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    unfold prep fallPC at path
    rw [pc_add _ 27 28 _ rfl] at path
    exact path
  have b : BodyReplay base stop t [mark base 28] u := by
    have left : t.regs.get? .x5 = some (lo <<< 3) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have right : t.regs.get? .x26 = some work :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
    have path := add_registers (region _ kt rfl) 28 (read_put _ _ _) (.Regidx 26) (.Regidx 5)
      (.Regidx 5) (lo <<< 3) work rfl left right
    rw [registerStep,fallPC,pc_add _ 28 29 _ rfl] at path
    exact path
  have c : BodyReplay base stop u [mark base 29] v := by
    have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt 29).scalar).run
        (put u .nextPC (fallPC base 29)) =
        .ok (.Retire_Success ()) (put (put u .nextPC (fallPC base 29)) .x17 12288) := rfl
    have path := retire_at (region _ ku rfl) 29 (read_put _ _ _) effect
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    unfold fallPC at path
    rw [pc_add _ 29 30 _ rfl] at path
    exact path
  have d : BodyReplay base stop v [mark base 30] w := by
    have src : v.regs.get? .x17 = some 12288 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have path := add_register_immediate (region _ kv rfl) 30 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) 1120 12288 rfl src
    rw [registerStep,fallPC,pc_add _ 30 31 _ rfl] at path
    exact path
  have e : BodyReplay base stop w [mark base 31] z := by
    have left : w.regs.get? .x17 = some 13408 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have right : w.regs.get? .x5 = some ((lo <<< 3) + work) := by
      unfold w v
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
        advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have path := add_registers (region _ kw rfl) 31 (read_put _ _ _) (.Regidx 5) (.Regidx 17)
      (.Regidx 17) 13408#64 ((lo <<< 3) + work) rfl left right
    have eq : 13408#64 + ((lo <<< 3) + work) = cell work lo := by
      rw [cell,BitVec.add_comm _ work,← BitVec.add_assoc,BitVec.add_comm _ work]
    rw [registerStep,fallPC,pc_add _ 31 32 _ rfl,eq] at path
    exact path
  have f : BodyReplay base stop z [observe (sitePC base 32) (siteAt 32) (cell work lo)]
      (picked base work lo value s) := by
    have src : z.regs.get? .x17 = some (cell work lo) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have addr : effectiveAddress z (siteAt 32) = cell work lo := by
      change (z.regs.get? .x17).getD 0 + 0#64 = _
      rw [src,BitVec.add_zero]
      rfl
    have input := grant _ (kept_put kz .nextPC (fallPC base 32) rfl) rfl
    have path := load_dword (region _ kz rfl) 32 (read_put _ _ _) (.Regidx 17) (.Regidx 11)
      0 (cell work lo) rfl src (by rw [show (0 : BitVec 12).signExtend 64 = 0#64 from rfl,BitVec.add_zero]; exact input)
    have data : mappedBytes (view p z) (cell work lo + (0 : BitVec 12).signExtend 64) 8 = value := by
      rw [show (0 : BitVec 12).signExtend 64 = 0#64 from rfl,BitVec.add_zero]
      exact word
    dsimp only at path
    rw [observed,addr,data,registerStep,fallPC,pc_add _ 32 33 _ rfl] at path
    exact path
  exact ⟨a.append (b.append (c.append (d.append (e.append f)))),advance_kept kz _ _ _ rfl⟩

end Discv5.NodesSend.RISCV64
