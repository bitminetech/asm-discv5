import ImportedProofs.Discv5OnHandshake.RISCV64Resume
import ImportedProofs.Discv5OnHandshake.Selection

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open PacketEncode.RISCV64 (ramView view_word)
variable {l : Layout} {d : SendMessage.Input} {q : Pointers} {v : Word} {p : Placement} {base stop : Word} {s : Machine}

theorem Positioned.keepSlot (h : Positioned base l q 22 s)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) (arg : s.regs.get? .x10 = some v) :
    let t := keepSlotState base v s
    BodyReplay base stop s (keepSlotTrace base) t ∧
    Positioned base l {q with slot := v, flag := 0} 24 t ∧ t.mem = s.mem ∧ Kept s t := by
  obtain ⟨path,last⟩ := keepSlot_run region h.pc arg
  refine ⟨path,⟨read_put _ _ _,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl, last⟩
  all_goals
    simp (disch := decide) only [keepSlotState,advance_here,advance_other] <;>
    first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
          | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender

theorem Positioned.fromCache (h : Positioned base l q 54 s)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) (arg : s.regs.get? .x10 = some v) :
    let t := fromCacheState base v s
    BodyReplay base stop s (fromCacheTrace base) t ∧
    Positioned base l {q with key := v + 32} (entrySite .verify) t ∧ t.mem = s.mem ∧ Kept s t := by
  obtain ⟨path,last⟩ := fromCache_run region h.pc arg
  refine ⟨path,⟨read_put _ _ _,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl, last⟩
  all_goals
    simp (disch := decide) only [fromCacheState,advance_here,advance_other] <;>
    first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
          | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender

theorem Positioned.fromRecord (h : Positioned base l q 45 s)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) :
    let t := branchState (fromRecordState base q.work s) (sitePC base 55)
    BodyReplay base stop s (fromRecordTrace base ++ [mark base 49]) t ∧
    Positioned base l {q with key := q.work + 2296, flag := 1} (entrySite .verify) t ∧ t.mem = s.mem ∧ Kept s t := by
  obtain ⟨path,last⟩ := fromRecord_run region h.pc h.ctx.work
  have jump := join_run (fun t k mem => region t (last.trans k) mem) (read_put _ _ _)
  have both := kept_put (kept_put last .nextPC (sitePC base 55) rfl) .PC (sitePC base 55) rfl
  refine ⟨path.append jump,⟨read_put _ _ _,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl, both⟩
  all_goals
    simp (disch := decide) only [fromRecordState,advance_here,advance_other,branchState,read_put_other] <;>
    first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
          | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender

end Discv5.OnHandshake.RISCV64
