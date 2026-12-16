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

def ivTrace (base : Address) := [mark base 20,mark base 21,mark base 22,mark base 23]

def sendIv (s : Machine) (base state head : Address) :=
  let t21 := advanceData s (sitePC base 21) .x10 state
  let t22 := advanceData t21 (sitePC base 22) .x11 head
  let t23 := advanceData t22 (sitePC base 23) .x12 16
  called t23 (childPC base .random) (sitePC base 24)

theorem send_iv {p : Placement} {s : Machine} {base stop state head : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 20))
    (a20 : s.regs.get? .x21 = some state)
    (a21 : s.regs.get? .x20 = some head)
    (aligned : Sail.BitVec.access (childPC base .random) 0 = 0#1) :
    BodyReplay base stop s (ivTrace base) (sendIv s base state head) ∧
    Kept s (sendIv s base state head) := by
  let t21 := advanceData s (sitePC base 21) .x10 state
  let t22 := advanceData t21 (sitePC base 22) .x11 head
  let t23 := advanceData t22 (sitePC base 23) .x12 16
  have k21 : Kept s t21 := advance_kept (.refl s) _ _ _ rfl
  have k22 : Kept s t22 := advance_kept k21 _ _ _ rfl
  have k23 : Kept s t23 := advance_kept k22 _ _ _ rfl
  have r20 : BodyReplay base stop s [mark base 20] t21 := by
    have h20 : s.regs.get? .x21 = some state := by
      exact a20
    have run := move_register (region _ (.refl s) rfl) 20 pc
      (.Regidx 21) (.Regidx 10) state rfl (h20)
    rw [registerStep,fallPC,pc_add _ 20 21 _ rfl] at run
    exact run
  have r21 : BodyReplay base stop t21 [mark base 21] t22 := by
    have h21 : t21.regs.get? .x20 = some head := by
      unfold t21
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact a21
    have run := move_register (region _ k21 rfl) 21 (read_put _ _ _)
      (.Regidx 20) (.Regidx 11) head rfl (h21)
    rw [registerStep,fallPC,pc_add _ 21 22 _ rfl] at run
    exact run
  have r22 : BodyReplay base stop t22 [mark base 22] t23 := by
    have run := add_register_immediate (region _ k22 rfl) 22 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 16 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 22 23 _ rfl] at run
    exact run
  have r23 : BodyReplay base stop t23 [mark base 23] (sendIv s base state head) :=
    call (region _ k23 rfl) 23 24 (read_put _ _ _) .random (-7748) rfl rfl rfl aligned
      (region _ (kept_put k23 .nextPC _ rfl) rfl).compressed
  exact ⟨r20.append (r21.append (r22.append (r23))),kept_put (kept_put (kept_put k23 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def sourceTrace (base : Address) := [mark base 24,mark base 25,mark base 26,mark base 27]

def sendSource (s : Machine) (base head state : Address) :=
  let t25 := advanceData s (sitePC base 25) .x10 (head+40)
  let t26 := advanceData t25 (sitePC base 26) .x11 (state+72)
  let t27 := advanceData t26 (sitePC base 27) .x12 32
  called t27 (childPC base .copy) (sitePC base 28)

theorem send_source {p : Placement} {s : Machine} {base stop head state : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 24))
    (a24 : s.regs.get? .x20 = some head)
    (a25 : s.regs.get? .x21 = some state)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s (sourceTrace base) (sendSource s base head state) ∧
    Kept s (sendSource s base head state) := by
  let t25 := advanceData s (sitePC base 25) .x10 (head+40)
  let t26 := advanceData t25 (sitePC base 26) .x11 (state+72)
  let t27 := advanceData t26 (sitePC base 27) .x12 32
  have k25 : Kept s t25 := advance_kept (.refl s) _ _ _ rfl
  have k26 : Kept s t26 := advance_kept k25 _ _ _ rfl
  have k27 : Kept s t27 := advance_kept k26 _ _ _ rfl
  have r24 : BodyReplay base stop s [mark base 24] t25 := by
    have h24 : s.regs.get? .x20 = some head := by
      exact a24
    have run := add_register_immediate (region _ (.refl s) rfl) 24 pc
      (.Regidx 20) (.Regidx 10) 40 head rfl (h24)
    rw [registerStep,fallPC,pc_add _ 24 25 _ rfl] at run
    exact run
  have r25 : BodyReplay base stop t25 [mark base 25] t26 := by
    have h25 : t25.regs.get? .x21 = some state := by
      unfold t25
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact a25
    have run := add_register_immediate (region _ k25 rfl) 25 (read_put _ _ _)
      (.Regidx 21) (.Regidx 11) 72 state rfl (h25)
    rw [registerStep,fallPC,pc_add _ 25 26 _ rfl] at run
    exact run
  have r26 : BodyReplay base stop t26 [mark base 26] t27 := by
    have run := add_register_immediate (region _ k26 rfl) 26 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 32 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 26 27 _ rfl] at run
    exact run
  have r27 : BodyReplay base stop t27 [mark base 27] (sendSource s base head state) :=
    call (region _ k27 rfl) 27 28 (read_put _ _ _) .copy (-8372) rfl rfl rfl aligned
      (region _ (kept_put k27 .nextPC _ rfl) rfl).compressed
  exact ⟨r24.append (r25.append (r26.append (r27))),kept_put (kept_put (kept_put k27 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def findTrace (base : Address) := [mark base 28,mark base 29,mark base 30,mark base 31]

def sendFind (s : Machine) (base work peer endpoint : Address) :=
  let t29 := advanceData s (sitePC base 29) .x10 work
  let t30 := advanceData t29 (sitePC base 30) .x11 peer
  let t31 := advanceData t30 (sitePC base 31) .x12 endpoint
  called t31 (childPC base .find) (sitePC base 32)

theorem send_find {p : Placement} {s : Machine} {base stop work peer endpoint : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 28))
    (a28 : s.regs.get? .x26 = some work)
    (a29 : s.regs.get? .x9 = some peer)
    (a30 : s.regs.get? .x18 = some endpoint)
    (aligned : Sail.BitVec.access (childPC base .find) 0 = 0#1) :
    BodyReplay base stop s (findTrace base) (sendFind s base work peer endpoint) ∧
    Kept s (sendFind s base work peer endpoint) := by
  let t29 := advanceData s (sitePC base 29) .x10 work
  let t30 := advanceData t29 (sitePC base 30) .x11 peer
  let t31 := advanceData t30 (sitePC base 31) .x12 endpoint
  have k29 : Kept s t29 := advance_kept (.refl s) _ _ _ rfl
  have k30 : Kept s t30 := advance_kept k29 _ _ _ rfl
  have k31 : Kept s t31 := advance_kept k30 _ _ _ rfl
  have r28 : BodyReplay base stop s [mark base 28] t29 := by
    have h28 : s.regs.get? .x26 = some work := by
      exact a28
    have run := move_register (region _ (.refl s) rfl) 28 pc
      (.Regidx 26) (.Regidx 10) work rfl (h28)
    rw [registerStep,fallPC,pc_add _ 28 29 _ rfl] at run
    exact run
  have r29 : BodyReplay base stop t29 [mark base 29] t30 := by
    have h29 : t29.regs.get? .x9 = some peer := by
      unfold t29
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact a29
    have run := move_register (region _ k29 rfl) 29 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) peer rfl (h29)
    rw [registerStep,fallPC,pc_add _ 29 30 _ rfl] at run
    exact run
  have r30 : BodyReplay base stop t30 [mark base 30] t31 := by
    have h30 : t30.regs.get? .x18 = some endpoint := by
      unfold t30 t29
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact a30
    have run := move_register (region _ k30 rfl) 30 (read_put _ _ _)
      (.Regidx 18) (.Regidx 12) endpoint rfl (h30)
    rw [registerStep,fallPC,pc_add _ 30 31 _ rfl] at run
    exact run
  have r31 : BodyReplay base stop t31 [mark base 31] (sendFind s base work peer endpoint) :=
    call (region _ k31 rfl) 31 32 (read_put _ _ _) .find (-2446) rfl rfl rfl aligned
      (region _ (kept_put k31 .nextPC _ rfl) rfl).compressed
  exact ⟨r28.append (r29.append (r30.append (r31))),kept_put (kept_put (kept_put k31 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.SendMessage.RISCV64
