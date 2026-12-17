import Proofs.Discv5LookupAdvanceRISCV64Emit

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


def outstandingNext (active held : Address) : SiteIndex :=
  if !((active ||| held) == 0#64) then 76 else 71


open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.SetEndpoint.RISCV64 (read_gpr_known decodeGPR_put_pc assignGPR
  assignGPR_run assignGPR_nextPC)

theorem or_registers {p : Placement} {t : Machine} {base stop : Address}
    (entry : Ready p t base stop)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (rhs lhs dst : regidx) (left right : Address)
    (op : (siteAt i).scalar = .RTYPE (rhs, lhs, dst, .OR))
    (knownLeft : decodeGPR t lhs = some left) (knownRight : decodeGPR t rhs = some right) :
    BodyReplay base stop t [observed t (sitePC base i) (siteAt i)] (registerStep base i t dst (left ||| right)) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst (left ||| right)
  have l := read_gpr_known prepared lhs left ((decodeGPR_put_pc _ _ _).trans knownLeft)
  have r := read_gpr_known prepared rhs right ((decodeGPR_put_pc _ _ _).trans knownRight)
  have run : (executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_RTYPE rhs lhs dst .OR).run prepared = _
    simp only [execute_RTYPE,run_bind,run_pure,l,r,assignGPR_run,RETIRE_SUCCESS,update]
  exact retire_at entry i pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

def outstandingTrace (base : Address) := [mark base 69,mark base 70]
def outstandingState (base active held : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 70) .x5 (active ||| held)) (sitePC base (outstandingNext active held))

theorem outstanding_run {p : Placement} {s : Machine} {base stop active held : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 69))
    (a : s.regs.get? .x18 = some active) (h : s.regs.get? .x21 = some held) :
    BodyReplay base stop s (outstandingTrace base) (outstandingState base active held s) ∧
      Kept s (outstandingState base active held s) := by
  let t := advanceData s (sitePC base 70) .x5 (active ||| held)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 69] t := by
    have path := or_registers (region _ (.refl s) rfl) 69 pc (.Regidx 21) (.Regidx 18)
      (.Regidx 5) active held rfl a h
    rw [registerStep,fallPC,pc_add _ 69 70 _ rfl] at path
    exact path
  have arg : t.regs.get? .x5 = some (active ||| held) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 70 + (18 : BitVec 13).signExtend 64 = sitePC base 76 :=
    pc_add base 70 76 _ rfl
  have fall : fallPC base 70 = sitePC base 71 := pc_add base 70 71 _ rfl
  have next := region _ (kept_put kt .nextPC (fallPC base 70) rfl) rfl
  have path := branch_register (region _ kt rfl) 70 (read_put _ _ _) next.compressed
    (.Regidx 5) (.Regidx 0) 18 .BNE rfl (active ||| held) 0#64 arg rfl
    (by rw [edge]; exact site_even next 76)
  dsimp only at path
  have pick : branchTaken .BNE (active ||| held) 0#64 = (!((active ||| held) == 0#64)) := by
    simp [branchTaken,bne]
  rw [edge,fall,pick] at path
  refine ⟨first.append ?_,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩
  unfold outstandingState outstandingNext
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.LookupAdvance.RISCV64
