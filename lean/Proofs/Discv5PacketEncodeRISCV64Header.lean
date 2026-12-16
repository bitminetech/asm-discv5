import Proofs.Discv5PacketEncodeRISCV64Auth

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)
open Discv5.SetEndpoint.RISCV64 (branchTaken)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {p : Placement} {base stop : Address} {s t : Machine}

def headerStep (t : Machine) (base len : Address) :=
  advanceData t (base+90#64) .x23 (len+39#64)
def headerCopy (t : Machine) (base len : Address) :=
  advanceData (headerStep t base len) (base+92#64) .x24 (len+39#64)
def headerReady (t : Machine) (base len : Address) :=
  advanceData (headerCopy t base len) (base+94#64) .x17 1#64

def headerState (linked : LinkedImage) (base : Address) (t : Machine) (len flag : Address) :=
  branchState (headerReady t base len) (sitePC linked base (if flag = 1#64 then 40 else 37))

def headerTrace (linked : LinkedImage) (base : Address) (t : Machine) (len : Address) :=
  [(t,siteAt linked 33),(headerStep t base len,siteAt linked 34),
   (headerCopy t base len,siteAt linked 35),(headerReady t base len,siteAt linked 36)]

theorem header_path (region : RouteReady linked p s base stop) (prior : Routing s t)
    {flag len : Address}
    (pc : t.regs.get? .PC = some (sitePC linked base 33))
    (code : s.regs.get? .x22 = some flag)
    (auth : t.regs.get? .x5 = some len) :
    let u := headerState linked base t len flag
    BodyReplay linked base stop t (headerTrace linked base t len) u ∧
    u.regs.get? .PC = some (sitePC linked base (if flag = 1#64 then 40 else 37)) ∧ Routing s u := by
  let a := headerStep t base len
  let b := headerCopy t base len
  let c := headerReady t base len
  have pa : Routing s a := .data prior _ .x23 _ (by decide)
  have pb : Routing s b := .data pa _ .x24 _ (by decide)
  have pc' : Routing s c := .data pb _ .x17 _ (by decide)
  have s33 : BodyReplay linked base stop t [(t,siteAt linked 33)] a := by
    have run := add_register_immediate (region _ prior) 33 pc (.Regidx 5) (.Regidx 23) 39 len rfl auth
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have s34 : BodyReplay linked base stop a [(a,siteAt linked 34)] b := by
    have arg : a.regs.get? .x23 = some (len+39#64) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := move_register (region _ pa) 34 (read_put _ _ _) (.Regidx 23) (.Regidx 24) _ rfl arg
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have s35 : BodyReplay linked base stop b [(b,siteAt linked 35)] c := by
    have run := add_register_immediate (region _ pb) 35 (read_put _ _ _) (.Regidx 0) (.Regidx 17) 1 0 rfl rfl
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have one : c.regs.get? .x17 = some 1#64 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have s36 := branch_path region pc' 36 40 37 (read_put _ _ _) (.Regidx 22) (.Regidx 17) 12 .BEQ rfl
    flag 1 ((pc'.keeps .x22 (by decide)).trans code) one (decide (flag = 1#64))
    (by apply Bool.eq_iff_iff.mpr; simp [branchTaken]) rfl rfl
  simp only [decide_eq_true_eq] at s36
  exact ⟨s33.append (s34.append (s35.append s36)),read_put _ _ _,.branch pc' _⟩

theorem header_result (linked : LinkedImage) (base : Address) (t : Machine) (len flag : Address) :
    let u := headerState linked base t len flag
    u.regs.get? .x23 = some (len+39#64) ∧ u.regs.get? .x24 = some (len+39#64) ∧ u.mem = t.mem := by
  simp [headerState,branchState,headerReady,headerCopy,headerStep,advanceData,read_put_other,read_put]
  rfl

end Discv5.PacketEncode.RISCV64
