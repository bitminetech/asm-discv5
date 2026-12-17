import Proofs.Discv5LookupAdvanceRISCV64Changes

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


variable {p : Placement} {s : Machine} {base stop : Address}

def emit_doneCall (s : Machine) (base v26 v9 ticket : Address) :=
  let t := advanceData s (sitePC base 73) .x10 v26
  let u := advanceData t (sitePC base 74) .x11 v9
  let w := advanceData u (sitePC base 75) .x12 ticket
  called w (childPC base .emit_done) (sitePC base 76)

def emit_doneEvents (base q : Address) : List Access :=
  [mark base 72,mark base 73,observe (sitePC base 74) (siteAt 74) (q+40),mark base 75]

theorem emit_done_call {v26 v9 ticket : Address} (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 72))
    (arg_v26 : s.regs.get? .x26 = some v26)
    (arg_v9 : s.regs.get? .x9 = some v9)
    (grant : ∀ u, Kept s u → u.mem = s.mem → WordRead p (put u .nextPC (fallPC base 74)) (v9+40))
    (word : mappedBytes (view p s) (v9+40#64) 8 = ticket)
    (aligned : Sail.BitVec.access (childPC base .emit_done) 0 = 0#1) :
    BodyReplay base stop s (emit_doneEvents base v9) (emit_doneCall s base v26 v9 ticket) ∧
      Kept s (emit_doneCall s base v26 v9 ticket) := by
  let t := advanceData s (sitePC base 73) .x10 v26
  let u := advanceData t (sitePC base 74) .x11 v9
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 72] t := by
    have run := move_register (region _ (.refl s) rfl) 72 pc
      (.Regidx 26) (.Regidx 10) v26 rfl arg_v26
    rw [registerStep,fallPC,pc_add _ 72 73 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x9 = some v9 := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_v9
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 73] u := by
    have run := move_register (region _ kt rfl) 73 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) v9 rfl h1
    rw [registerStep,fallPC,pc_add _ 73 74 _ rfl] at run
    exact run
  let w := advanceData u (sitePC base 75) .x12 ticket
  have kw : Kept s w := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [observe (sitePC base 74) (siteAt 74) (v9+40)] w := by
    have h2 : u.regs.get? .x9 = some v9 :=
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans h1
    have addr : effectiveAddress u (siteAt 74) = v9+40 := by
      change (u.regs.get? .x9).getD 0 + 40#64 = _
      rw [h2]
      rfl
    have data : mappedBytes (view p u) (v9+40#64) 8 = ticket := word
    have path := load_dword (region _ ku rfl) 74 (read_put _ _ _) (.Regidx 9) (.Regidx 12)
      40 v9 rfl h2 (grant _ ku rfl)
    dsimp only at path
    rw [observed,addr,show (40 : BitVec 12).signExtend 64 = 40#64 from rfl,data,
      registerStep,fallPC,pc_add _ 74 75 _ rfl] at path
    exact path
  have jump : BodyReplay base stop w [mark base 75] (emit_doneCall s base v26 v9 ticket) :=
    emit_done_jump (fun m h hm => region m (kw.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append jump)),kept_put (kept_put (kept_put kw .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.LookupAdvance.RISCV64
