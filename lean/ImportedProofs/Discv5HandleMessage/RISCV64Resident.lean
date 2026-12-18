import ImportedProofs.Discv5HandleMessage.RISCV64IdCopy

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 400000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open OnPong.RISCV64 (Returned)
variable {t : Machine}

/-- Each ABI save register has an actual value in the Sail register file. -/
def Resident (s : Machine) := ∀ i < 13, ∃ v, savedGpr s i = some v

theorem Resident.write {r : Register} {v : RegisterType r} (a : Resident s) :
    Resident (put s r v) := by
  have cell (q : Register) (old : ∃ w, s.regs.get? q = some w) :
      ∃ w, (put s r v).regs.get? q = some w := by
    by_cases eq : q = r
    · subst q
      exact ⟨v,read_put _ _ _⟩
    · rw [read_put_other _ _ _ _ eq]
      exact old
  intro i hi
  have old := a i hi
  match i with
  | 0 => exact cell .x1 old
  | 1 => exact cell .x8 old
  | 2 => exact cell .x9 old
  | 3 => exact cell .x18 old
  | 4 => exact cell .x19 old
  | 5 => exact cell .x20 old
  | 6 => exact cell .x21 old
  | 7 => exact cell .x22 old
  | 8 => exact cell .x23 old
  | 9 => exact cell .x24 old
  | 10 => exact cell .x25 old
  | 11 => exact cell .x26 old
  | 12 => exact cell .x27 old
  | _ + 13 => omega

theorem Resident.advance {r : Register} {v : RegisterType r} {pc : Address}
    (a : Resident s) : Resident (advanceData s pc r v) :=
  a.write.write.write

theorem Resident.branch {pc : Address} (a : Resident s) :
    Resident (branchState s pc) := a.write.write

theorem Resident.store {i : SiteIndex} {q v : Word} (a : Resident s) :
    Resident (storedWord p base i s q v) := by
  intro j hj
  have eq : savedGpr (storedWord p base i s q v) j = savedGpr s j := by
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp (disch := decide) only [savedGpr,stored_reg]
    | _ + 13 => omega
  rw [eq]
  exact a j hj

theorem Resident.call {dest back : Address} (a : Resident s) :
    Resident (called s dest back) := by
  unfold called
  repeat apply Resident.write
  exact a

theorem Resident.returned (a : Resident s) (ret : Returned s t) : Resident t := by
  intro j hj
  rw [ret.saved j hj]
  exact a j hj

end Discv5.HandleMessage.RISCV64
