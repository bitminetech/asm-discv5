import Proofs.Discv5OnPongRISCV64FrameSteps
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

def idSizeJump (v : Address) := !(v == 8#64)
def idSizeTarget (v : Address) : SiteIndex := if idSizeJump v then 99 else 18
def idSizeTrace (base : Address) : List Access := [mark base 16,mark base 17]

private theorem idSizeTest : ∀ v : Address, branchTaken .BNE v 8 = idSizeJump v := by
  intro v
  rfl

def idSizeState (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 17) .x17 8) (sitePC base (idSizeTarget v))

theorem idSize_run {p : Placement} {s : Machine} {base stop : Address} {v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 16)) (arg : s.regs.get? .x5 = some v) :
    BodyReplay base stop s (idSizeTrace base) (idSizeState base v s) ∧ Kept s (idSizeState base v s) := by
  let u := advanceData s (sitePC base 17) .x17 8
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 16] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 16 pc
      (.Regidx 0) (.Regidx 17) 8 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 16 17 _ rfl] at run
    exact run
  have left : u.regs.get? .x5 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have right : u.regs.get? .x17 = some 8 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 17 + (236 : BitVec 13).signExtend 64 = sitePC base 99 :=
    pc_add base 17 99 _ rfl
  have fall : fallPC base 17 = sitePC base 18 := pc_add base 17 18 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 17) rfl) rfl
  have path := branch_register (region u ku rfl) 17 (read_put _ _ _) next.compressed
    (.Regidx 5) (.Regidx 17) 236 .BNE rfl v 8 left right
    (by rw [edge]; exact site_even next 99)
  dsimp only at path
  rw [edge,fall,idSizeTest] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold idSizeState idSizeTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path


def kindJump (v : Address) := !(v == 1#64)
def kindTarget (v : Address) : SiteIndex := if kindJump v then 82 else 43
def kindTrace (base : Address) : List Access := [mark base 41,mark base 42]

private theorem kindTest : ∀ v : Address, branchTaken .BNE v 1 = kindJump v := by
  intro v
  rfl

def kindState (base : Address) (v : Address) (s : Machine) :=
  branchState (advanceData s (sitePC base 42) .x17 1) (sitePC base (kindTarget v))

theorem kind_run {p : Placement} {s : Machine} {base stop : Address} {v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 41)) (arg : s.regs.get? .x5 = some v) :
    BodyReplay base stop s (kindTrace base) (kindState base v s) ∧ Kept s (kindState base v s) := by
  let u := advanceData s (sitePC base 42) .x17 1
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 41] u := by
    have run := add_register_immediate (region _ (.refl s) rfl) 41 pc
      (.Regidx 0) (.Regidx 17) 1 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 41 42 _ rfl] at run
    exact run
  have left : u.regs.get? .x5 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have right : u.regs.get? .x17 = some 1 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : sitePC base 42 + (120 : BitVec 13).signExtend 64 = sitePC base 82 :=
    pc_add base 42 82 _ rfl
  have fall : fallPC base 42 = sitePC base 43 := pc_add base 42 43 _ rfl
  have next := region _ (kept_put ku .nextPC (fallPC base 42) rfl) rfl
  have path := branch_register (region u ku rfl) 42 (read_put _ _ _) next.compressed
    (.Regidx 5) (.Regidx 17) 120 .BNE rfl v 1 left right
    (by rw [edge]; exact site_even next 82)
  dsimp only at path
  rw [edge,fall,kindTest] at path
  refine ⟨first.append ?_,kept_put (kept_put ku .nextPC _ rfl) .PC _ rfl⟩
  unfold kindState kindTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path


end Discv5.OnPong.RISCV64
