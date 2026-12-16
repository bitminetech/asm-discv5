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

def countTrace (base : Address) := [mark base 40,mark base 41,mark base 42,mark base 43]

def sendCount (s : Machine) (base head counter : Address) :=
  let t41 := advanceData s (sitePC base 41) .x10 (head+16)
  let t42 := advanceData t41 (sitePC base 42) .x11 counter
  let t43 := advanceData t42 (sitePC base 43) .x12 4
  called t43 (childPC base .storeBE) (sitePC base 44)

theorem send_count {p : Placement} {s : Machine} {base stop head counter : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 40))
    (a40 : s.regs.get? .x20 = some head)
    (a41 : s.regs.get? .x5 = some counter)
    (aligned : Sail.BitVec.access (childPC base .storeBE) 0 = 0#1) :
    BodyReplay base stop s (countTrace base) (sendCount s base head counter) ∧
    Kept s (sendCount s base head counter) := by
  let t41 := advanceData s (sitePC base 41) .x10 (head+16)
  let t42 := advanceData t41 (sitePC base 42) .x11 counter
  let t43 := advanceData t42 (sitePC base 43) .x12 4
  have k41 : Kept s t41 := advance_kept (.refl s) _ _ _ rfl
  have k42 : Kept s t42 := advance_kept k41 _ _ _ rfl
  have k43 : Kept s t43 := advance_kept k42 _ _ _ rfl
  have r40 : BodyReplay base stop s [mark base 40] t41 := by
    have h40 : s.regs.get? .x20 = some head := by
      exact a40
    have run := add_register_immediate (region _ (.refl s) rfl) 40 pc
      (.Regidx 20) (.Regidx 10) 16 head rfl (h40)
    rw [registerStep,fallPC,pc_add _ 40 41 _ rfl] at run
    exact run
  have r41 : BodyReplay base stop t41 [mark base 41] t42 := by
    have h41 : t41.regs.get? .x5 = some counter := by
      unfold t41
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact a41
    have run := move_register (region _ k41 rfl) 41 (read_put _ _ _)
      (.Regidx 5) (.Regidx 11) counter rfl (h41)
    rw [registerStep,fallPC,pc_add _ 41 42 _ rfl] at run
    exact run
  have r42 : BodyReplay base stop t42 [mark base 42] t43 := by
    have run := add_register_immediate (region _ k42 rfl) 42 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 4 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 42 43 _ rfl] at run
    exact run
  have r43 : BodyReplay base stop t43 [mark base 43] (sendCount s base head counter) :=
    call (region _ k43 rfl) 43 44 (read_put _ _ _) .storeBE (-8228) rfl rfl rfl aligned
      (region _ (kept_put k43 .nextPC _ rfl) rfl).compressed
  exact ⟨r40.append (r41.append (r42.append (r43))),kept_put (kept_put (kept_put k43 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def suffixTrace (base : Address) := [mark base 44,mark base 45,mark base 46,mark base 47]

def sendSuffix (s : Machine) (base state head : Address) :=
  let t45 := advanceData s (sitePC base 45) .x10 state
  let t46 := advanceData t45 (sitePC base 46) .x11 (head+20)
  let t47 := advanceData t46 (sitePC base 47) .x12 8
  called t47 (childPC base .random) (sitePC base 48)

theorem send_suffix {p : Placement} {s : Machine} {base stop state head : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 44))
    (a44 : s.regs.get? .x21 = some state)
    (a45 : s.regs.get? .x20 = some head)
    (aligned : Sail.BitVec.access (childPC base .random) 0 = 0#1) :
    BodyReplay base stop s (suffixTrace base) (sendSuffix s base state head) ∧
    Kept s (sendSuffix s base state head) := by
  let t45 := advanceData s (sitePC base 45) .x10 state
  let t46 := advanceData t45 (sitePC base 46) .x11 (head+20)
  let t47 := advanceData t46 (sitePC base 47) .x12 8
  have k45 : Kept s t45 := advance_kept (.refl s) _ _ _ rfl
  have k46 : Kept s t46 := advance_kept k45 _ _ _ rfl
  have k47 : Kept s t47 := advance_kept k46 _ _ _ rfl
  have r44 : BodyReplay base stop s [mark base 44] t45 := by
    have h44 : s.regs.get? .x21 = some state := by
      exact a44
    have run := move_register (region _ (.refl s) rfl) 44 pc
      (.Regidx 21) (.Regidx 10) state rfl (h44)
    rw [registerStep,fallPC,pc_add _ 44 45 _ rfl] at run
    exact run
  have r45 : BodyReplay base stop t45 [mark base 45] t46 := by
    have h45 : t45.regs.get? .x20 = some head := by
      unfold t45
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact a45
    have run := add_register_immediate (region _ k45 rfl) 45 (read_put _ _ _)
      (.Regidx 20) (.Regidx 11) 20 head rfl (h45)
    rw [registerStep,fallPC,pc_add _ 45 46 _ rfl] at run
    exact run
  have r46 : BodyReplay base stop t46 [mark base 46] t47 := by
    have run := add_register_immediate (region _ k46 rfl) 46 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 8 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 46 47 _ rfl] at run
    exact run
  have r47 : BodyReplay base stop t47 [mark base 47] (sendSuffix s base state head) :=
    call (region _ k47 rfl) 47 48 (read_put _ _ _) .random (-7824) rfl rfl rfl aligned
      (region _ (kept_put k47 .nextPC _ rfl) rfl).compressed
  exact ⟨r44.append (r45.append (r46.append (r47))),kept_put (kept_put (kept_put k47 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def nonceTrace (base : Address) := [mark base 53,mark base 54,mark base 55,mark base 56]

def sendNonce (s : Machine) (base state head : Address) :=
  let t54 := advanceData s (sitePC base 54) .x10 state
  let t55 := advanceData t54 (sitePC base 55) .x11 (head+16)
  let t56 := advanceData t55 (sitePC base 56) .x12 12
  called t56 (childPC base .random) (sitePC base 57)

theorem send_nonce {p : Placement} {s : Machine} {base stop state head : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 53))
    (a53 : s.regs.get? .x21 = some state)
    (a54 : s.regs.get? .x20 = some head)
    (aligned : Sail.BitVec.access (childPC base .random) 0 = 0#1) :
    BodyReplay base stop s (nonceTrace base) (sendNonce s base state head) ∧
    Kept s (sendNonce s base state head) := by
  let t54 := advanceData s (sitePC base 54) .x10 state
  let t55 := advanceData t54 (sitePC base 55) .x11 (head+16)
  let t56 := advanceData t55 (sitePC base 56) .x12 12
  have k54 : Kept s t54 := advance_kept (.refl s) _ _ _ rfl
  have k55 : Kept s t55 := advance_kept k54 _ _ _ rfl
  have k56 : Kept s t56 := advance_kept k55 _ _ _ rfl
  have r53 : BodyReplay base stop s [mark base 53] t54 := by
    have h53 : s.regs.get? .x21 = some state := by
      exact a53
    have run := move_register (region _ (.refl s) rfl) 53 pc
      (.Regidx 21) (.Regidx 10) state rfl (h53)
    rw [registerStep,fallPC,pc_add _ 53 54 _ rfl] at run
    exact run
  have r54 : BodyReplay base stop t54 [mark base 54] t55 := by
    have h54 : t54.regs.get? .x20 = some head := by
      unfold t54
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact a54
    have run := add_register_immediate (region _ k54 rfl) 54 (read_put _ _ _)
      (.Regidx 20) (.Regidx 11) 16 head rfl (h54)
    rw [registerStep,fallPC,pc_add _ 54 55 _ rfl] at run
    exact run
  have r55 : BodyReplay base stop t55 [mark base 55] t56 := by
    have run := add_register_immediate (region _ k55 rfl) 55 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 12 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 55 56 _ rfl] at run
    exact run
  have r56 : BodyReplay base stop t56 [mark base 56] (sendNonce s base state head) :=
    call (region _ k56 rfl) 56 57 (read_put _ _ _) .random (-7852) rfl rfl rfl aligned
      (region _ (kept_put k56 .nextPC _ rfl) rfl).compressed
  exact ⟨r53.append (r54.append (r55.append (r56))),kept_put (kept_put (kept_put k56 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.SendMessage.RISCV64
