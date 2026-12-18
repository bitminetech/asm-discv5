import ImportedProofs.Discv5HandleMessage.RISCV64Inspect

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

def blankTrace (base work : Address) :=
  setLengthTrace base work ++ clearIdTrace base work

def blankState (p : Placement) (base work n : Address) (s : Machine) :=
  let t := setLengthState p base work n s
  clearIdState p base work t

theorem blank_run {work n : Address} (region : RegionReady p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 65))
    (arg : s.regs.get? .x26 = some work) (len : s.regs.get? .x18 = some n)
    (length : CanStore p s base 65 (work+72#64))
    (after : RegionReady p (setLengthState p base work n s) base stop)
    (blank : CanStore p (setLengthState p base work n s) base 66 (work+64#64)) :
    BodyReplay base stop s (blankTrace base work) (blankState p base work n s) ∧
      Kept s (blankState p base work n s) ∧ (blankState p base work n s).regs.get? .PC = some (sitePC base 67) := by
  have a := setLength_run region pc arg len length.1 length.2
  let t := setLengthState p base work n s
  have pct : t.regs.get? .PC = some (sitePC base 66) := by
    rw [← show fallPC base 65 = sitePC base 66 from pc_add _ _ _ _ rfl]
    exact read_put _ _ _
  have ptr : t.regs.get? .x26 = some work :=
    (stored_reg _ _ _ _ _ _ _ (by decide) (by decide)).trans arg
  have b := clearId_run after pct ptr blank.1 blank.2
  have kt : Kept s t := stored_kept _ _ _ _ _ _
  refine ⟨a.append b,kt.trans (stored_kept _ _ _ _ _ _),?_⟩
  rw [← show fallPC base 66 = sitePC base 67 from pc_add _ _ _ _ rfl]
  exact read_put _ _ _

theorem blank_gpr (p : Placement) (base work n : Address) (s : Machine) (r : Register)
    (h : r ≠ .PC) (g : r ≠ .nextPC) :
    (blankState p base work n s).regs.get? r = s.regs.get? r := by
  simp (disch := assumption) only [blankState,clearIdState,setLengthState,stored_reg]

end Discv5.HandleMessage.RISCV64
