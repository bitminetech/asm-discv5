import Proofs.Discv5OnMessagePacketRISCV64Cells

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def noSessionJump (v : Address) := (v == 0#64)
def noSessionTarget (v : Address) : SiteIndex := if noSessionJump v then 38 else 21
def noSessionTrace (base : Address) := [mark base 20]

def noSessionState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (noSessionTarget v))

theorem noSession_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 20)) (arg : s.regs.get? .x10 = some v) :
    BodyReplay base stop s (noSessionTrace base) (noSessionState base v s) ∧
      Kept s (noSessionState base v s) := by
  have edge : sitePC base 20 + (56 : BitVec 13).signExtend 64 = sitePC base 38 :=
    pc_add base 20 38 _ rfl
  have fall : fallPC base 20 = sitePC base 21 := pc_add base 20 21 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 20) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 20 pc next.compressed
    (.Regidx 10) (.Regidx 0) 56 .BEQ rfl v 0 arg rfl
    (by rw [edge]; exact site_even next 38)
  dsimp only at path
  have pick : branchTaken .BEQ v 0 = noSessionJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold noSessionState noSessionTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def badTagJump (v : Address) := !(v == 0#64)
def badTagTarget (v : Address) : SiteIndex := if badTagJump v then 38 else 32
def badTagTrace (base : Address) := [mark base 31]

def badTagState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (badTagTarget v))

theorem badTag_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 31)) (arg : s.regs.get? .x10 = some v) :
    BodyReplay base stop s (badTagTrace base) (badTagState base v s) ∧
      Kept s (badTagState base v s) := by
  have edge : sitePC base 31 + (20 : BitVec 13).signExtend 64 = sitePC base 38 :=
    pc_add base 31 38 _ rfl
  have fall : fallPC base 31 = sitePC base 32 := pc_add base 31 32 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 31) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 31 pc next.compressed
    (.Regidx 10) (.Regidx 0) 20 .BNE rfl v 0 arg rfl
    (by rw [edge]; exact site_even next 38)
  dsimp only at path
  have pick : branchTaken .BNE v 0 = badTagJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold badTagState badTagTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

def hasSlotJump (v : Address) := !(v == 0#64)
def hasSlotTarget (v : Address) : SiteIndex := if hasSlotJump v then 54 else 45
def hasSlotTrace (base : Address) := [mark base 44]

def hasSlotState (base : Address) (v : Address) (s : Machine) :=
  branchState s (sitePC base (hasSlotTarget v))

theorem hasSlot_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 44)) (arg : s.regs.get? .x19 = some v) :
    BodyReplay base stop s (hasSlotTrace base) (hasSlotState base v s) ∧
      Kept s (hasSlotState base v s) := by
  have edge : sitePC base 44 + (26 : BitVec 13).signExtend 64 = sitePC base 54 :=
    pc_add base 44 54 _ rfl
  have fall : fallPC base 44 = sitePC base 45 := pc_add base 44 45 _ rfl
  have next := region _ (kept_put (.refl s) .nextPC (fallPC base 44) rfl) rfl
  have path := branch_register (region _ (.refl s) rfl) 44 pc next.compressed
    (.Regidx 19) (.Regidx 0) 26 .BNE rfl v 0 arg rfl
    (by rw [edge]; exact site_even next 54)
  dsimp only at path
  have pick : branchTaken .BNE v 0 = hasSlotJump v := by
    rfl
  rw [edge,fall,pick] at path
  refine ⟨?_,kept_put (kept_put (.refl s) .nextPC _ rfl) .PC _ rfl⟩
  unfold hasSlotState hasSlotTarget
  split <;> rename_i test <;> simp only [test,if_true] at path <;> exact path

end Discv5.OnMessagePacket.RISCV64
