import ImportedProofs.Discv5OnHandshake.RISCV64Reads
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

open OnMessagePacket (challengeSlot marker challenge_slot)
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite word_regs)

def reserved (base : Word) (q : Pointers) (s : Machine) :=
  advanceData (reserveState base q.work s) (sitePC base 31) .x5 10240

theorem Positioned.reserve (h : Positioned base l q 26 s)
    (v : l.Valid d) (work : q.work = l.scratch.base)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (mapping : WordMapping l p (arena l).base)
    (grant : ∀ t, Kept s t → t.mem = s.mem → OrdinaryWordWrite t (arena l).base
      (p.physical (arena l).base)) :
    let t := sizeState p base (arena l).base 10240 (reserved base q s)
    BodyReplay base stop s
      (reserveTrace base ++ ([mark base 30] ++ sizeTrace base (arena l).base)) t ∧
    Positioned base l q (entrySite .decode) t ∧ Before q t .decode ∧
    Store l (ramView p s) (ramView p t) (arena l).base 10240 := by
  obtain ⟨a,ka⟩ := reserve_run region h.pc h.ctx.work
  have b := capacity_run (region _ ka rfl) (read_put _ _ _) (advance_here _ _ _ _ (by decide))
  have kb : Kept s (reserved base q s) := advance_kept ka _ _ _ rfl
  have addr : q.work + 13536 = (arena l).base := by rw [work]; rfl
  have arg : (reserved base q s).regs.get? .x11 = some (arena l).base := by
    simp (disch := decide) only [reserved,reserveState,advance_other,advance_here,addr]
  have c := size_run (v5 := 10240) (fun t k mem => region t (kb.trans k) mem)
    (read_put _ _ _) arg (advance_here _ _ _ _ (by decide))
    (by rw [BitVec.add_zero]; exact grant _ (kept_put kb .nextPC _ rfl) rfl)
    (by rw [BitVec.add_zero]; exact (record_areas v 0 (by decide)).align.2.1)
  let t := sizeState p base (arena l).base 10240 (reserved base q s)
  have pos : Positioned base l q (entrySite .decode) t := by
    refine ⟨?_,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩
    · unfold t sizeState storedWord
      rw [read_put,fallPC,pc_add _ 31 32 _ rfl]
      rfl
    all_goals
      simp (disch := decide) only [t,sizeState,storedWord,word_regs,read_put_other,reserved,reserveState,advance_other]
      first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
            | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender
  refine ⟨a.append (b.append c),pos,⟨pos.ctx,?_⟩,?_⟩
  · simp (disch := decide) only [sizeState,storedWord,word_regs,read_put_other,arg,addr]
  · unfold sizeState
    rw [BitVec.add_zero]
    exact initialize_store (s := reserved base q s) (pc := base) v mapping

theorem Positioned.consume {j : Nat} (h : Positioned base l q (resumeSite .put) s)
    (v : l.Valid d) (bound : j < 32) (slot : q.slot = (challengeSlot l j).base)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (mapping : WordMapping l p (marker l j).base)
    (grant : OrdinaryWordWrite (put s .nextPC (fallPC base 112))
      (marker l j).base (p.physical (marker l j).base)) :
    let t := consumeState p base (challengeSlot l j).base s
    BodyReplay base stop s (consumeTrace base (challengeSlot l j).base) t ∧
    Positioned base l q 113 t ∧ Consumed l j (ramView p s) (ramView p t) := by
  have align := SendMessage.offset_aligned (off := 64) (n := 8) (challenge_slot v bound).2.1
    (by change 64+8 ≤ 136; decide) (by decide) (by decide)
  have path := consume_run region h.pc (h.ctx.slot.trans (congrArg some slot)) grant align.2
  refine ⟨path,⟨?_,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,consume_store (pc := base) v bound mapping⟩
  · unfold consumeState storedWord
    rw [read_put,fallPC,pc_add _ 112 113 _ rfl]
  all_goals
    simp (disch := decide) only [consumeState,storedWord,word_regs,read_put_other]
    first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
          | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender

end Discv5.OnHandshake.RISCV64
