import ImportedProofs.Discv5OnHandshake.RISCV64Peers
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

theorem Positioned.checkLength (h : Positioned base l q 24 s)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (value : (ramView p s).read64 (q.work + 352) = v)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (q.work + 352)) :
    let t := absentRecordState base v (readCountState base v s)
    BodyReplay base stop s
      (readCountTrace base q.work ++ absentRecordTrace base) t ∧
    Positioned base l q (absentRecordTarget v) t ∧ t.mem = s.mem ∧ Kept s t := by
  rw [view_word] at value
  obtain ⟨a,ka⟩ := readCount_run region h.pc h.ctx.work grant value
  obtain ⟨b,kb⟩ := absentRecord_run (v := v) (fun t k mem => region t (ka.trans k) mem)
    (read_put _ _ _) (advance_here _ _ _ _ (by decide))
  refine ⟨a.append b,⟨read_put _ _ _,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl,ka.trans kb⟩
  all_goals
    simp (disch := decide) only [absentRecordState,branchState,read_put_other,readCountState,advance_other]
    first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
          | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender

theorem Positioned.checkVerdict (h : Positioned base l q 64 s)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (value : (ramView p s).read64 (q.work + 11016) = v)
    (grant : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (q.work + 11016)) :
    let t := badSignatureState base v (expectedOneState base (readVerdictState base v (resultAddrState base q.work s)))
    BodyReplay base stop s
      (resultAddrTrace base ++ (readVerdictTrace base (q.work + 11016) ++ (expectedOneTrace base ++ badSignatureTrace base))) t ∧
    Positioned base l q (badSignatureTarget v) t ∧ t.mem = s.mem ∧ Kept s t := by
  rw [view_word] at value
  obtain ⟨a,ka⟩ := resultAddr_run region h.pc h.ctx.work
  obtain ⟨b,kb⟩ := readVerdict_run (v5 := q.work+11016) (word := v)
    (fun t k mem => region t (ka.trans k) mem) (read_put _ _ _) (advance_here _ _ _ _ (by decide))
    (fun t k mem => by rw [BitVec.add_zero]; exact grant t (ka.trans k) mem)
    (by rw [BitVec.add_zero]; exact value)
  have ab := ka.trans kb
  obtain ⟨c,kc⟩ := expectedOne_run (fun t k mem => region t (ab.trans k) mem) (read_put _ _ _)
  have abc := ab.trans kc
  obtain ⟨e,ke⟩ := badSignature_run (v := v) (fun t k mem => region t (abc.trans k) mem)
    (read_put _ _ _) ((advance_other _ _ .x17 1 .x5 (by decide) (by decide) (by decide)).trans
      (advance_here _ _ _ _ (by decide))) (advance_here _ _ _ _ (by decide))
  refine ⟨a.append (b.append (c.append e)),⟨read_put _ _ _,?_,⟨⟨?_,?_,?_,?_,?_⟩,?_⟩⟩,rfl,abc.trans ke⟩
  all_goals
    simp (disch := decide) only [badSignatureState,branchState,read_put_other,readVerdictState,expectedOneState,resultAddrState,advance_other]
    first | exact h.sp | exact h.ctx.work | exact h.ctx.state | exact h.ctx.slot
          | exact h.ctx.key | exact h.ctx.flag | exact h.ctx.sender

end Discv5.OnHandshake.RISCV64
