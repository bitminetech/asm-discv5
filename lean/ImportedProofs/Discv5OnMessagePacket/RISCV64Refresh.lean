import ImportedProofs.Discv5OnMessagePacket.RISCV64Launch

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite patchWord word_regs)

def updateEvents (base work slot : Address) :=
  loadNowTrace base work ++ (tickTrace base ++ refreshTrace base slot)

def updateStamp (p : Placement) (base slot now : Address) (s : Machine) :=
  let loaded := loadNowState base now s
  let advanced := tickState base now loaded
  refreshState p base slot (now+1) advanced

theorem update_stamp {p : Placement} {base stop : Address} {s : Machine} {work slot now : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 32))
    (ctx : Context work s) (stored : s.regs.get? .x19 = some (slot))
    (data : mappedBytes (view p s) (work+24) 8 = now)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (work+24))
    (write : ∀ t, Kept s t → t.mem = s.mem →
      OrdinaryWordWrite t (slot+64) (p.physical (slot+64)))
    (aligned : (slot+64).toNat % 8 = 0) :
    let t := updateStamp p base slot now s
    BodyReplay base stop s (updateEvents base work slot) t ∧
    t.regs.get? .PC = some (sitePC base (entrySite .dispatch)) ∧ Context work t ∧
    t.mem = (patchWord s (p.physical (slot+64)) (now+1)).mem ∧
    t.regs.get? .x2 = s.regs.get? .x2 := by
  obtain ⟨a,k₁⟩ := loadNow_run region pc ctx.workReg read data
  let u := loadNowState base now s
  have next : ∀ t, Kept u t → t.mem = u.mem → Ready p t base stop :=
    fun t k same => region t (k₁.trans k) same
  obtain ⟨b,k₂⟩ := tick_run (v5 := now) next (read_put _ _ _)
    (advance_here _ _ _ _ (by decide))
  let v := tickState base now u
  have both : Kept s v := k₁.trans k₂
  have held : v.regs.get? .x19 = some slot := by
    simpa (disch := decide) only [v,u,tickState,loadNowState,advance_other] using stored
  have c := refresh_run (v5 := now+1)
    (fun t (k : Kept v t) same => region t (both.trans k) same)
    (read_put _ _ _) held (advance_here _ _ _ _ (by decide))
    (write _ (kept_put both .nextPC _ rfl) rfl) aligned
  refine ⟨a.append (b.append c),?_,⟨?_,?_,?_⟩,rfl,?_⟩
  · unfold updateStamp refreshState storedWord
    rw [read_put,fallPC,pc_add _ 34 35 _ rfl]
    rfl
  all_goals
    simp (disch := decide) only [updateStamp,refreshState,storedWord,read_put_other,
      word_regs,tickState,loadNowState,advance_other]
    all_goals first | exact ctx.workReg | exact ctx.sender | exact ctx.endpoint

end Discv5.OnMessagePacket.RISCV64
