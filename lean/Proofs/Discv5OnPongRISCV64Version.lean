import Proofs.Discv5OnPongRISCV64Widths
namespace Discv5.OnPong.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def familyJump (v : Address) := (v == 4#64)
def familyTarget (v : Address) : SiteIndex := if familyJump v then 69 else 68
def familyTrace (base : Address) : List Access := [mark base 66,mark base 67]

private theorem familyTest : ∀ v : Address, branchTaken .BEQ v 4 = familyJump v := by
  intro v
  rfl

def familyState (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 67) .x17 4) (sitePC base (familyTarget v))

theorem family_run {p : Placement} {s : Machine} {base stop : Address} {v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 66)) (arg : s.regs.get? .x22 = some v) :
    BodyReplay base stop s (familyTrace base) (familyState base v s) ∧ Kept s (familyState base v s) := by
  let u := advanceData s (sitePC base 67) .x17 4
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 66] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 66 pc
      (.Regidx 0) (.Regidx 17) 4 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 66 67 _ rfl] at run
    exact run
  have left : u.regs.get? .x22 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have right : u.regs.get? .x17 = some 4 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 67 + (6 : BitVec 13).signExtend 64 = sitePC base 69 :=
    pc_add base 67 69 _ rfl
  have fall : fallPC base 67 = sitePC base 68 := pc_add base 67 68 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 67) rfl) rfl
  have path := branch_register (region u ku rfl) 67 (read_put _ _ _) next.compressed
    (.Regidx 22) (.Regidx 17) 6 .BEQ rfl v 4 left right
    (by rw [edge]; exact site_even next 69)
  dsimp only at path
  rw [edge,fall,familyTest] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold familyState familyTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path


def sixTrace (base : Address) := [mark base 68]

def sixState (base : Address) (s : Machine) :=
  let t69 := advanceData s (sitePC base 69) .x5 6
  t69

theorem six_run {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 68)) :
    BodyReplay base stop s (sixTrace base) (sixState base s) ∧
      Kept s (sixState base s) := by
  let t69 := advanceData s (sitePC base 69) .x5 6
  have k69 : Kept s t69 := advance_kept (.refl s) _ _ _ rfl
  have r68 : BodyReplay base stop s [mark base 68] t69 := by
    have run := add_register_immediate (region _ (.refl s) rfl) 68 pc
      (.Regidx 0) (.Regidx 5) (6) 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 68 69 _ rfl] at run
    exact run
  exact ⟨r68,k69⟩


end Discv5.OnPong.RISCV64
