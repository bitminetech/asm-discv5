import Proofs.Discv5SendMessageRISCV64Flag

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def probeTrace (base : Address) := [mark base 72,mark base 73,mark base 74,mark base 75]

def sendProbe (s : Machine) (base state probePtr : Address) :=
  let t73 := advanceData s (sitePC base 73) .x10 state
  let t74 := advanceData t73 (sitePC base 74) .x11 (probePtr+24)
  let t75 := advanceData t74 (sitePC base 75) .x12 4
  called t75 (childPC base .random) (sitePC base 76)

theorem send_probe {p : Placement} {s : Machine} {base stop state probePtr : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 72))
    (a72 : s.regs.get? .x21 = some state)
    (a73 : s.regs.get? .x22 = some probePtr)
    (aligned : Sail.BitVec.access (childPC base .random) 0 = 0#1) :
    BodyReplay base stop s (probeTrace base) (sendProbe s base state probePtr) ∧
    Kept s (sendProbe s base state probePtr) := by
  let t73 := advanceData s (sitePC base 73) .x10 state
  let t74 := advanceData t73 (sitePC base 74) .x11 (probePtr+24)
  let t75 := advanceData t74 (sitePC base 75) .x12 4
  have k73 : Kept s t73 := advance_kept (.refl s) _ _ _ rfl
  have k74 : Kept s t74 := advance_kept k73 _ _ _ rfl
  have k75 : Kept s t75 := advance_kept k74 _ _ _ rfl
  have r72 : BodyReplay base stop s [mark base 72] t73 := by
    have h72 : s.regs.get? .x21 = some state := by
      exact a72
    have run := move_register (region _ (.refl s) rfl) 72 pc
      (.Regidx 21) (.Regidx 10) state rfl (h72)
    rw [registerStep,fallPC,pc_add _ 72 73 _ rfl] at run
    exact run
  have r73 : BodyReplay base stop t73 [mark base 73] t74 := by
    have h73 : t73.regs.get? .x22 = some probePtr := by
      unfold t73
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact a73
    have run := add_register_immediate (region _ k73 rfl) 73 (read_put _ _ _)
      (.Regidx 22) (.Regidx 11) 24 probePtr rfl (h73)
    rw [registerStep,fallPC,pc_add _ 73 74 _ rfl] at run
    exact run
  have r74 : BodyReplay base stop t74 [mark base 74] t75 := by
    have run := add_register_immediate (region _ k74 rfl) 74 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 4 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 74 75 _ rfl] at run
    exact run
  have r75 : BodyReplay base stop t75 [mark base 75] (sendProbe s base state probePtr) :=
    call (region _ k75 rfl) 75 76 (read_put _ _ _) .random (-7912) rfl rfl rfl aligned
      (region _ (kept_put k75 .nextPC _ rfl) rfl).compressed
  exact ⟨r72.append (r73.append (r74.append (r75))),kept_put (kept_put (kept_put k75 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def sendTrace (base : Address) := [mark base 94,mark base 95,mark base 96]

def sendSend (s : Machine) (base work endpoint : Address) :=
  let t95 := advanceData s (sitePC base 95) .x10 work
  let t96 := advanceData t95 (sitePC base 96) .x11 endpoint
  called t96 (childPC base .send) (sitePC base 97)

theorem send_send {p : Placement} {s : Machine} {base stop work endpoint : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 94))
    (a94 : s.regs.get? .x26 = some work)
    (a95 : s.regs.get? .x18 = some endpoint)
    (aligned : Sail.BitVec.access (childPC base .send) 0 = 0#1) :
    BodyReplay base stop s (sendTrace base) (sendSend s base work endpoint) ∧
    Kept s (sendSend s base work endpoint) := by
  let t95 := advanceData s (sitePC base 95) .x10 work
  let t96 := advanceData t95 (sitePC base 96) .x11 endpoint
  have k95 : Kept s t95 := advance_kept (.refl s) _ _ _ rfl
  have k96 : Kept s t96 := advance_kept k95 _ _ _ rfl
  have r94 : BodyReplay base stop s [mark base 94] t95 := by
    have h94 : s.regs.get? .x26 = some work := by
      exact a94
    have run := move_register (region _ (.refl s) rfl) 94 pc
      (.Regidx 26) (.Regidx 10) work rfl (h94)
    rw [registerStep,fallPC,pc_add _ 94 95 _ rfl] at run
    exact run
  have r95 : BodyReplay base stop t95 [mark base 95] t96 := by
    have h95 : t95.regs.get? .x18 = some endpoint := by
      unfold t95
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact a95
    have run := move_register (region _ k95 rfl) 95 (read_put _ _ _)
      (.Regidx 18) (.Regidx 11) endpoint rfl (h95)
    rw [registerStep,fallPC,pc_add _ 95 96 _ rfl] at run
    exact run
  have r96 : BodyReplay base stop t96 [mark base 96] (sendSend s base work endpoint) :=
    call (region _ k96 rfl) 96 97 (read_put _ _ _) .send (-2886) rfl rfl rfl aligned
      (region _ (kept_put k96 .nextPC _ rfl) rfl).compressed
  exact ⟨r94.append (r95.append (r96)),kept_put (kept_put (kept_put k96 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.SendMessage.RISCV64
