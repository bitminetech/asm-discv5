import Proofs.Discv5LookupAdvanceRISCV64Control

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


def tallyTrace (base : Address) := [mark base 36]

def tally (base v : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 37) .x18 (v+1)
  t

theorem tally_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 36)) (src : s.regs.get? .x18 = some v) :
    BodyReplay base stop s (tallyTrace base) (tally base v s) ∧
      Kept s (tally base v s) := by
  let t := advanceData s (sitePC base 37) .x18 (v+1)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 36] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 36 pc
      (.Regidx 18) (.Regidx 18) 1 v rfl src
    rw [registerStep,fallPC,pc_add _ 36 37 _ rfl] at run
    exact run
  exact ⟨a,kt⟩

def countStepTrace (base : Address) := [mark base 37,mark base 38]

def countStep (base v : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 38) .x19 (v+1)
  branchState t (sitePC base 27)

theorem countStep_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 37)) (src : s.regs.get? .x19 = some v) :
    BodyReplay base stop s (countStepTrace base) (countStep base v s) ∧
      Kept s (countStep base v s) := by
  let t := advanceData s (sitePC base 38) .x19 (v+1)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 37] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 37 pc
      (.Regidx 19) (.Regidx 19) 1 v rfl src
    rw [registerStep,fallPC,pc_add _ 37 38 _ rfl] at run
    exact run
  have next := region _ (kept_put kt .nextPC (fallPC base 38) rfl) rfl
  have b := jumpAt (region _ kt rfl) 38 27 (read_put _ _ _) (-36) rfl rfl next.compressed
  exact ⟨a.append b,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩

def resetPassTrace (base : Address) := [mark base 39,mark base 40]

def resetPass (base : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 40) .x19 0
  advanceData t (sitePC base 41) .x21 0

theorem resetPass_run {p : Placement} {s : Machine} {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 39)) :
    BodyReplay base stop s (resetPassTrace base) (resetPass base s) ∧
      Kept s (resetPass base s) := by
  let t := advanceData s (sitePC base 40) .x19 0
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 39] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 39 pc
      (.Regidx 0) (.Regidx 19) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 39 40 _ rfl] at run
    exact run
  have b : BodyReplay base stop t [mark base 40] (resetPass base s) := by
    have run := add_register_immediate (region _ kt rfl) 40 (read_put _ _ _)
      (.Regidx 0) (.Regidx 21) 0 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 40 41 _ rfl] at run
    exact run
  exact ⟨a.append b,advance_kept kt _ _ _ rfl⟩

def askStepTrace (base : Address) := [mark base 67,mark base 68]

def askStep (base v : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 68) .x19 (v+1)
  branchState t (sitePC base 41)

theorem askStep_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 67)) (src : s.regs.get? .x19 = some v) :
    BodyReplay base stop s (askStepTrace base) (askStep base v s) ∧
      Kept s (askStep base v s) := by
  let t := advanceData s (sitePC base 68) .x19 (v+1)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 67] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 67 pc
      (.Regidx 19) (.Regidx 19) 1 v rfl src
    rw [registerStep,fallPC,pc_add _ 67 68 _ rfl] at run
    exact run
  have next := region _ (kept_put kt .nextPC (fallPC base 68) rfl) rfl
  have b := jumpAt (region _ kt rfl) 68 41 (read_put _ _ _) (-80) rfl rfl next.compressed
  exact ⟨a.append b,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩

def launchedTrace (base : Address) := [mark base 64,mark base 65]

def launched (base v : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 65) .x18 (v+1)
  branchState t (sitePC base 67)

theorem launched_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 64)) (src : s.regs.get? .x18 = some v) :
    BodyReplay base stop s (launchedTrace base) (launched base v s) ∧
      Kept s (launched base v s) := by
  let t := advanceData s (sitePC base 65) .x18 (v+1)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 64] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 64 pc
      (.Regidx 18) (.Regidx 18) 1 v rfl src
    rw [registerStep,fallPC,pc_add _ 64 65 _ rfl] at run
    exact run
  have next := region _ (kept_put kt .nextPC (fallPC base 65) rfl) rfl
  have b := jumpAt (region _ kt rfl) 65 67 (read_put _ _ _) (4) rfl rfl next.compressed
  exact ⟨a.append b,kept_put (kept_put kt .nextPC _ rfl) .PC _ rfl⟩

def delayedTrace (base : Address) := [mark base 66]

def delayed (base v : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 67) .x21 (v+1)
  t

theorem delayed_run {p : Placement} {s : Machine} {base stop v : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 66)) (src : s.regs.get? .x21 = some v) :
    BodyReplay base stop s (delayedTrace base) (delayed base v s) ∧
      Kept s (delayed base v s) := by
  let t := advanceData s (sitePC base 67) .x21 (v+1)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have a : BodyReplay base stop s [mark base 66] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 66 pc
      (.Regidx 21) (.Regidx 21) 1 v rfl src
    rw [registerStep,fallPC,pc_add _ 66 67 _ rfl] at run
    exact run
  exact ⟨a,kt⟩

end Discv5.LookupAdvance.RISCV64
