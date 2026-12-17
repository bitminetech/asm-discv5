import Proofs.Discv5LookupAdvanceRISCV64Table

namespace Discv5.LookupAdvance.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.SetEndpoint.RISCV64 (read_gpr_known decodeGPR_put_pc assignGPR
  assignGPR_run assignGPR_nextPC)

theorem divide {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop) (pc : s.regs.get? .PC = some (sitePC base 24))
    (v : Address) (lo : s.regs.get? .x5 = some v) (denom : s.regs.get? .x6 = some 1848#64) :
    BodyReplay base stop s [mark base 24]
      (advanceData s (sitePC base 25) .x22 (BitVec.ofNat 64 (v.toNat / 1848))) := by
  let t := put s .nextPC (fallPC base 24)
  let out := assignGPR t (.Regidx 22) (BitVec.ofNat 64 (v.toNat / 1848))
  have left := read_gpr_known t (.Regidx 5) v ((decodeGPR_put_pc _ _ _).trans lo)
  have right := read_gpr_known t (.Regidx 6) 1848#64 ((decodeGPR_put_pc _ _ _).trans denom)
  have nonzero : (Sail.BitVec.toNatInt 1848#64 == 0) = false := rfl
  have quotient : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt v) (Sail.BitVec.toNatInt 1848#64)) =
      BitVec.ofNat 64 (v.toNat / 1848) := by
    unfold to_bits_truncate Sail.get_slice_int
    let q := v.toNat / 1848
    change (BitVec.ofInt 65 (q : Int)).extractLsb' 0 64 = BitVec.ofNat 64 q
    rw [BitVec.ofInt_natCast, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  have run : (executeScalar (siteAt 24).scalar).run t = .ok (.Retire_Success ()) out := by
    change (execute_DIV (.Regidx 6) (.Regidx 5) (.Regidx 22) true).run t = _
    simp only [execute_DIV,run_bind,run_pure,left,right,if_true,Functions.not,
      nonzero,Bool.not_true,Bool.false_and,Bool.false_eq_true,if_false,quotient,assignGPR_run]
    rfl
  have path := retire_at entry 24 pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))
  unfold out t fallPC at path
  rw [pc_add _ 24 25 _ rfl] at path
  exact path

theorem subtract_registers {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (rhs lhs dst : regidx) (left right : Address)
    (op : (siteAt i).scalar = .RTYPE (rhs, lhs, dst, .SUB))
    (knownLeft : decodeGPR t lhs = some left) (knownRight : decodeGPR t rhs = some right) :
    BodyReplay base stop t [observed t (sitePC base i) (siteAt i)] (registerStep base i t dst (left - right)) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst (left - right)
  have l := read_gpr_known prepared lhs left ((decodeGPR_put_pc _ _ _).trans knownLeft)
  have r := read_gpr_known prepared rhs right ((decodeGPR_put_pc _ _ _).trans knownRight)
  have run : (executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_RTYPE rhs lhs dst .SUB).run prepared = _
    simp only [execute_RTYPE,run_bind,run_pure,l,r,assignGPR_run,RETIRE_SUCCESS,update]
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

def indexed (base q origin : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 23) .x5 (q-origin)
  let u := advanceData t (sitePC base 24) .x6 1848
  let v := advanceData u (sitePC base 25) .x22 (BitVec.ofNat 64 ((q-origin).toNat / 1848))
  let w := advanceData v (sitePC base 26) .x18 0
  advanceData w (sitePC base 27) .x19 0

def indexTrace (base : Address) := [mark base 22,mark base 23,mark base 24,mark base 25,mark base 26]

theorem index_run {p : Placement} {s : Machine} {base stop q origin : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 22))
    (look : s.regs.get? .x9 = some q) (start : s.regs.get? .x5 = some origin) :
    BodyReplay base stop s (indexTrace base) (indexed base q origin s) ∧
      Kept s (indexed base q origin s) := by
  let t := advanceData s (sitePC base 23) .x5 (q-origin)
  let u := advanceData t (sitePC base 24) .x6 1848
  let v := advanceData u (sitePC base 25) .x22 (BitVec.ofNat 64 ((q-origin).toNat / 1848))
  let w := advanceData v (sitePC base 26) .x18 0
  let z := advanceData w (sitePC base 27) .x19 0
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have kw : Kept s w := advance_kept kv _ _ _ rfl
  have a : BodyReplay base stop s [mark base 22] t := by
    have run := subtract_registers (region _ (.refl s) rfl) 22 pc (.Regidx 5) (.Regidx 9)
      (.Regidx 5) q origin rfl look start
    rw [registerStep,fallPC,pc_add _ 22 23 _ rfl] at run
    exact run
  have b : BodyReplay base stop t [mark base 23] u := by
    have run := add_register_immediate (region _ kt rfl) 23 (read_put _ _ _)
      (.Regidx 0) (.Regidx 6) 1848 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 23 24 _ rfl] at run
    exact run
  have val : u.regs.get? .x5 = some (q-origin) := by
    unfold u
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have c := divide (region u ku rfl) (read_put _ _ _) (q-origin) val
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  have d : BodyReplay base stop v [mark base 25] w := by
    have run := add_register_immediate (region _ kv rfl) 25 (read_put _ _ _)
      (.Regidx 0) (.Regidx 18) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 25 26 _ rfl] at run
    exact run
  have e : BodyReplay base stop w [mark base 26] z := by
    have run := add_register_immediate (region _ kw rfl) 26 (read_put _ _ _)
      (.Regidx 0) (.Regidx 19) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 26 27 _ rfl] at run
    exact run
  exact ⟨a.append (b.append (c.append (d.append e))),advance_kept kw _ _ _ rfl⟩

end Discv5.LookupAdvance.RISCV64
