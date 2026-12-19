import ImportedProofs.Discv5OnHandshake.RISCV64Enter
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

structure Positioned (base : Word) (l : Layout) (q : Pointers)
    (site : SiteIndex) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC base site)
  sp : s.regs.get? .x2 = some (resumeSP l)
  ctx : Context q s

theorem Resume.position {port : Port} (h : Resume base l q port s) :
    Positioned base l q (resumeSite port) s :=
  ⟨h.pc,h.sp,h.ctx⟩

theorem Positioned.miss (h : Positioned base l q (resumeSite .probe) s)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) (arg : s.regs.get? .x10 = some v) :
    let t := missState base v s
    BodyReplay base stop s (missTrace base) t ∧
    Positioned base l q (missTarget v) t ∧ t.mem = s.mem ∧ Kept s t := by
  obtain ⟨path,last⟩ := miss_run region h.pc arg
  refine ⟨path,⟨read_put _ _ _,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl,last⟩
  all_goals
    simp (disch := decide) only [missState,branchState,read_put_other]
    first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
          | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender

theorem Positioned.decodeFailed (h : Positioned base l q (resumeSite .decode) s)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) (arg : s.regs.get? .x10 = some v) :
    let t := decodeFailedState base v s
    BodyReplay base stop s (decodeFailedTrace base) t ∧
    Positioned base l q (decodeFailedTarget v) t ∧ t.mem = s.mem ∧ Kept s t := by
  obtain ⟨path,last⟩ := decodeFailed_run region h.pc arg
  refine ⟨path,⟨read_put _ _ _,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl,last⟩
  all_goals
    simp (disch := decide) only [decodeFailedState,branchState,read_put_other]
    first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
          | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender

theorem Positioned.idMismatch (h : Positioned base l q (resumeSite .equal) s)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) (arg : s.regs.get? .x10 = some v) :
    let t := idMismatchState base v s
    BodyReplay base stop s (idMismatchTrace base) t ∧
    Positioned base l q (idMismatchTarget v) t ∧ t.mem = s.mem ∧ Kept s t := by
  obtain ⟨path,last⟩ := idMismatch_run region h.pc arg
  refine ⟨path,⟨read_put _ _ _,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl,last⟩
  all_goals
    simp (disch := decide) only [idMismatchState,branchState,read_put_other]
    first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
          | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender

theorem Positioned.noPeer (h : Positioned base l q (resumeSite .node) s)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) (arg : s.regs.get? .x10 = some v) :
    let t := noPeerState base v s
    BodyReplay base stop s (noPeerTrace base) t ∧
    Positioned base l q (noPeerTarget v) t ∧ t.mem = s.mem ∧ Kept s t := by
  obtain ⟨path,last⟩ := noPeer_run region h.pc arg
  refine ⟨path,⟨read_put _ _ _,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl,last⟩
  all_goals
    simp (disch := decide) only [noPeerState,branchState,read_put_other]
    first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
          | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender

theorem Positioned.badIdentity (h : Positioned base l q (resumeSite .verify) s)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) (arg : s.regs.get? .x10 = some v) :
    let t := badIdentityState base v s
    BodyReplay base stop s (badIdentityTrace base) t ∧
    Positioned base l q (badIdentityTarget v) t ∧ t.mem = s.mem ∧ Kept s t := by
  obtain ⟨path,last⟩ := badIdentity_run region h.pc arg
  refine ⟨path,⟨read_put _ _ _,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl,last⟩
  all_goals
    simp (disch := decide) only [badIdentityState,branchState,read_put_other]
    first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
          | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender

theorem Positioned.badKey (h : Positioned base l q (resumeSite .derive) s)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) (arg : s.regs.get? .x10 = some v) :
    let t := badKeyState base v s
    BodyReplay base stop s (badKeyTrace base) t ∧
    Positioned base l q (badKeyTarget v) t ∧ t.mem = s.mem ∧ Kept s t := by
  obtain ⟨path,last⟩ := badKey_run region h.pc arg
  refine ⟨path,⟨read_put _ _ _,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl,last⟩
  all_goals
    simp (disch := decide) only [badKeyState,branchState,read_put_other]
    first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
          | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender

theorem Positioned.badTag (h : Positioned base l q (resumeSite .openMessage) s)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) (arg : s.regs.get? .x10 = some v) :
    let t := badTagState base v s
    BodyReplay base stop s (badTagTrace base) t ∧
    Positioned base l q (badTagTarget v) t ∧ t.mem = s.mem ∧ Kept s t := by
  obtain ⟨path,last⟩ := badTag_run region h.pc arg
  refine ⟨path,⟨read_put _ _ _,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl,last⟩
  all_goals
    simp (disch := decide) only [badTagState,branchState,read_put_other]
    first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
          | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender

theorem Positioned.cached (h : Positioned base l q 113 s)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) (arg : s.regs.get? .x21 = some v) :
    let t := cachedState base v s
    BodyReplay base stop s (cachedTrace base) t ∧
    Positioned base l q (cachedTarget v) t ∧ t.mem = s.mem ∧ Kept s t := by
  obtain ⟨path,last⟩ := cached_run region h.pc arg
  refine ⟨path,⟨read_put _ _ _,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl,last⟩
  all_goals
    simp (disch := decide) only [cachedState,branchState,read_put_other]
    first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
          | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender

end Discv5.OnHandshake.RISCV64
