import ImportedProofs.Discv5LookupAdvance.RISCV64Point
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def pendingEvents (base q : Address) (hit : Bool) :=
  pendingTrace base q ++ (if hit then tallyTrace base else [])

theorem pending_read {acc : Nat} (_o : Start p base l i peers d code initial) (h : Indexed p base l i code initial (sitePC base 33) s)
    (node : s.regs.get? .x20 = some (candidateArea l i.lookup j).base) (idx : s.regs.get? .x19 = some (BitVec.ofNat 64 j.val))
    (total : s.regs.get? .x18 = some (BitVec.ofNat 64 acc))
    (flag : (ramView p s).read64 ((candidateArea l i.lookup j).base+104) = cand.state)
    (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 33)) ((candidateArea l i.lookup j).base+104)) :
    ∃ t, BodyReplay base (link initial) s (pendingEvents base (candidateArea l i.lookup j).base (asked cand)) t ∧
      Indexed p base l i code initial (sitePC base 37) t ∧ t.regs.get? .x19 = some (BitVec.ofNat 64 j.val) ∧
      t.regs.get? .x18 = some (BitVec.ofNat 64 (counted acc cand)) ∧
      (ramView p t) = (ramView p s) ∧ Guard p base initial t := by
  let u := pendingState base cand.state s
  have word : mappedBytes (view p s) ((candidateArea l i.lookup j).base+104#64) 8 = cand.state := by
    rw [← view_word]
    exact flag
  obtain ⟨path,kept⟩ := pending_run guard h.pc node grant word
  have keep := travel_pendingState s base cand.state
  have pins : Indexed p base l i code initial (sitePC base (pendingNext cand.state)) u :=
    keep.pins h (read_put _ _ _)
  have xPos : u.regs.get? .x19 = some (BitVec.ofNat 64 j.val) := keep.pos.trans idx
  have xTotal : u.regs.get? .x18 = some (BitVec.ofNat 64 acc) := keep.total.trans total
  have cg : Guard p base initial u := fun t k m => guard t (kept.trans k) m
  cases hit : asked cand with
  | false =>
    have target : pendingNext cand.state = 37 := by
      change (cand.state == 1#64) = false at hit
      rw [pendingNext,hit]
      rfl
    rw [target] at pins
    rw [counted,hit,pendingEvents]
    simp only [Bool.false_eq_true,if_false,List.append_nil]
    exact ⟨u,path,pins,xPos,xTotal,rfl,cg⟩
  | true =>
    have target : pendingNext cand.state = 36 := by
      change (cand.state == 1#64) = true at hit
      rw [pendingNext,hit]
      rfl
    rw [target] at pins
    obtain ⟨last,kv⟩ := tally_run cg pins.pc xTotal
    have bump := travel_tally u base (BitVec.ofNat 64 acc)
    rw [counted,hit]
    refine ⟨_,path.append last,bump.pins pins (read_put _ _ _),?_,?_,rfl,fun t k m => cg t (kv.trans k) m⟩
    · unfold tally
      rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact xPos
    · unfold tally
      rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
      exact congrArg some (next_word acc)

end Discv5.LookupAdvance.RISCV64
