import Proofs.Discv5RequestsResendRISCV64Word

namespace Discv5.RequestsResend.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

def deadlineTrace (base work slot : Address) : List Access :=
  [observe (sitePC base 46) (siteAt 46) (work+24#64),mark base 47,
    observe (sitePC base 48) (siteAt 48) (slot+128#64)]

def expiry (base now : Address) (s : Machine) :=
  let t := advanceData s (sitePC base 47) .x5 now
  advanceData t (sitePC base 48) .x5 (now+1000)

def refreshed (p : Placement) (base slot now : Address) (s : Machine) :=
  storedWord p base 48 (expiry base now s) (slot+128#64) (now+1000)

theorem deadline_run {p : Placement} {s : Machine} {base stop work slot now : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 46))
    (arg : s.regs.get? .x26 = some work) (dst : s.regs.get? .x18 = some slot)
    (grant : WordRead p (put s .nextPC (fallPC base 46)) (work+24#64))
    (time : mappedBytes (view p s) (work+24#64) 8 = now)
    (write : OrdinaryWordWrite (put (expiry base now s) .nextPC (fallPC base 48))
      (slot+128#64) (p.physical (slot+128#64)))
    (aligned : (slot+128#64).toNat % 8 = 0) :
    BodyReplay base stop s (deadlineTrace base work slot) (refreshed p base slot now s) := by
  let t := advanceData s (sitePC base 47) .x5 now
  let u := expiry base now s
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have a : BodyReplay base stop s [observe (sitePC base 46) (siteAt 46) (work+24#64)] t := by
    have addr : effectiveAddress s (siteAt 46) = work+24 := by
      change (s.regs.get? .x26).getD 0 + 24#64 = _
      rw [arg]
      rfl
    have path := load_dword (region _ (.refl s) rfl) 46 pc (.Regidx 26) (.Regidx 5)
      24 work rfl arg grant
    dsimp only at path
    rw [observed,addr,show (24 : BitVec 12).signExtend 64 = 24#64 from rfl,time,
      registerStep,fallPC,pc_add _ 46 47 _ rfl] at path
    exact path
  have b : BodyReplay base stop t [mark base 47] u := by
    have src : t.regs.get? .x5 = some now :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := add_register_immediate (region _ kt rfl) 47 (read_put _ _ _)
      (.Regidx 5) (.Regidx 5) 1000 now rfl src
    rw [registerStep,fallPC,pc_add _ 47 48 _ rfl] at run
    exact run
  have src : u.regs.get? .x5 = some (now+1000) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have loc : u.regs.get? .x18 = some slot := by
    unfold u expiry
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact dst
  have addr : effectiveAddress u (siteAt 48) = slot+128#64 := by
    change (u.regs.get? .x18).getD 0 + 128#64 = _
    rw [loc]
    rfl
  have d := store_dword (region u ku rfl) 48 (read_put _ _ _) (.Regidx 5) (.Regidx 18)
    128 slot (now+1000) rfl loc src write aligned
  dsimp only at d
  rw [observed,addr] at d
  exact a.append (b.append d)

end Discv5.RequestsResend.RISCV64
