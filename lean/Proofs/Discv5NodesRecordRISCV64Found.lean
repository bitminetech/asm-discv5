import Proofs.Discv5NodesRecordRISCV64LookupCalls

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData OrdinaryWordWrite)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000



def countTrace (l : Layout) (base : Address) :=
  [observe (sitePC base 118) (siteAt 118) l.found.base,mark base 119,
   observe (sitePC base 120) (siteAt 120) l.found.base]

def raised (base n : Address) (s : Machine) :=
  advanceData (advanceData s (sitePC base 119) .x5 n) (sitePC base 120) .x5 (n+1#64)

def counted (l : Layout) (p : Placement) (base n : Address) (s : Machine) :=
  storedWord p base 120 (raised base n s) l.found.base (n+1#64)

theorem count_run {l : Layout} {p : Placement} {s : Machine} {base stop n : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 118))
    (lookup : s.regs.get? .x19 = some l.lookup)
    (grant : WordRead p (put s .nextPC (fallPC base 118)) l.found.base)
    (data : mappedBytes (view p s) l.found.base 8 = n)
    (write : OrdinaryWordWrite (put (raised base n s) .nextPC (fallPC base 120))
      l.found.base (p.physical l.found.base))
    (aligned : l.found.base.toNat % 8 = 0) :
    BodyReplay base stop s (countTrace l base) (counted l p base n s) ∧
    (counted l p base n s).regs.get? .PC = some (sitePC base 121) := by
  let a := advanceData s (sitePC base 119) .x5 n
  let b := raised base n s
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have kb : Kept s b := advance_kept ka _ _ _ rfl
  have addr : l.lookup+(40 : BitVec 12).signExtend 64 = l.found.base := rfl
  have r118 : BodyReplay base stop s [observe (sitePC base 118) (siteAt 118) l.found.base] a := by
    have run := load_dword (region _ (.refl s) rfl) 118 pc (.Regidx 19) (.Regidx 5) 40 l.lookup rfl lookup grant
    have ea : effectiveAddress s (siteAt 118) = l.found.base := by
      change (s.regs.get? .x19).getD 0 + (40 : BitVec 12).signExtend 64 = _
      rw [lookup]; rfl
    dsimp only at run
    rw [observed,ea,addr,data,registerStep,fallPC,pc_add _ 118 119 _ rfl] at run
    exact run
  have r119 : BodyReplay base stop a [mark base 119] b := by
    have reg : a.regs.get? .x5 = some n := advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ ka rfl) 119 (read_put _ _ _)
      (.Regidx 5) (.Regidx 5) 1 n rfl reg
    rw [registerStep,fallPC,pc_add _ 119 120 _ rfl] at run
    exact run
  have r120 : BodyReplay base stop b [observe (sitePC base 120) (siteAt 120) l.found.base]
      (counted l p base n s) := by
    have reg : b.regs.get? .x5 = some (n+1#64) := advance_value _ _ _ _ (by decide)
    have saved : b.regs.get? .x19 = some l.lookup := by
      unfold b raised
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact lookup
    have run := store_dword (region _ kb rfl) 120 (read_put _ _ _) (.Regidx 5) (.Regidx 19)
      40 l.lookup (n+1#64) rfl saved reg write aligned
    have ea : effectiveAddress b (siteAt 120) = l.found.base := by
      change (b.regs.get? .x19).getD 0 + (40 : BitVec 12).signExtend 64 = _
      rw [saved]; rfl
    dsimp only at run
    rw [observed,ea,addr] at run
    exact run
  refine ⟨r118.append (r119.append r120),?_⟩
  change (put _ .PC (fallPC base 120)).regs.get? .PC = _
  rw [read_put,fallPC,pc_add _ 120 121 _ rfl]

end Discv5.NodesRecord.RISCV64
