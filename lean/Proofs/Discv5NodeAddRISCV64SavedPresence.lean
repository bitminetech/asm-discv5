import Proofs.Discv5NodeAddRISCV64Find
import Proofs.Discv5NodeAddRISCV64Restore

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement savedGpr)
open Discv5.SetEndpoint.RISCV64 (destination destination_type assignGPR)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def SavedPresence (s : Machine) : Prop := ∀ i < 13, ∃ value, savedGpr s i = some value

theorem SavedPresence.put {s : Machine} (ready : SavedPresence s) (r : Register) (value : RegisterType r) :
    SavedPresence (Discv5.RISCV64.LinuxRAM.put s r value) := by
  intro i fit
  rw [saved_read _ i fit]
  by_cases h : destination i = r
  · subst r
    rw [read_put]
    exact ⟨_, rfl⟩
  · rw [read_put_other _ _ _ _ h, ← saved_read _ i fit]
    exact ready i fit

theorem SavedPresence.assign {s : Machine} (ready : SavedPresence s) (reg : regidx) (value : Address) :
    SavedPresence (assignGPR s reg value) := by
  cases reg with
  | Regidx n =>
    split_gpr n <;> first | exact ready | exact ready.put _ _

theorem SavedPresence.step {s : Machine} (ready : SavedPresence s) (base : Address) (i : SiteIndex)
    (reg : regidx) (value : Address) : SavedPresence (registerStep base i s reg value) :=
  (((ready.put .nextPC _).assign reg value).put .PC _)

theorem SavedPresence.branch {s : Machine} (ready : SavedPresence s) (target : Address) :
    SavedPresence (branchState s target) := ((ready.put .nextPC target).put .PC target)

theorem SavedPresence.enter {s : Machine} (ready : SavedPresence s) (base : Address) (child : Child) (offset : Nat) :
    SavedPresence (entered base child offset s) := (((ready.put .nextPC _).put .x1 _).put .PC _)

theorem SavedPresence.endpoint {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    SavedPresence (endpointEntered p s base) := by
  have start : SavedPresence (pushState p s base 13) := by
    intro i fit
    rw [saved_values_equal]
    exact entry.saved i fit
  exact (((((start.step _ _ _ _).step _ _ _ _).step _ _ _ _).step _ _ _ _).step _ _ _ _).enter _ _ _

theorem SavedPresence.afterEndpoint {s t : Machine} (ready : SavedPresence s)
    (kept : Discv5.ENREndpoint.RISCV64.Kept s t) : SavedPresence t := by
  intro i fit
  rw [saved_read _ i fit, kept.registers _ ?_, ← saved_read _ i fit]
  · exact ready i fit
  · match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
    | _ + 13 => omega

theorem SavedPresence.beforeEqual {s t : Machine} (ready : SavedPresence t) (p : Placement) (base : Address) :
    SavedPresence (equalEntered p s t base) :=
  ((((ready.step _ _ _ _).step _ _ _ _).step _ _ _ _).step _ _ _ _).enter _ _ _

theorem SavedPresence.afterEqual {s t : Machine} (ready : SavedPresence s)
    (kept : Discv5.Model.ByteEqual.RISCV64.Preserves s t) : SavedPresence t := by
  intro i fit
  rw [saved_read _ i fit, kept.registers _ ?_, ← saved_read _ i fit]
  · exact ready i fit
  · match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
    | _ + 13 => omega

theorem SavedPresence.beforeFind {s t : Machine} (ready : SavedPresence t) (base : Address) :
    SavedPresence (findEntered s t base) := ((ready.step _ _ _ _).step _ _ _ _).enter _ _ _

end Discv5.NodeAdd.RISCV64
