import ImportedProofs.Discv5LookupAdvance.X86_64Point
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def pendingEvents (base q : Address) (hit : Bool) :=
  pendingTrace base q ++ (if hit then tallyTrace base else [])

theorem pending_read {acc : Nat} (o : Start l i peers d code initial) (h : Indexed l i code initial (sitePC initial.rip 25) s)
    (node : s.regs.r13 = (candidateArea l i.lookup j).base) (idx : s.regs.r12 = (BitVec.ofNat 64 j.val))
    (total : s.regs.rbp = (BitVec.ofNat 64 acc))
    (flag : (byteView s.mem).read64 ((candidateArea l i.lookup j).base+104) = cand.state)
    (guard : Guard initial s) :
    ∃ t, Replay initial.rip (continuation initial) s (pendingEvents initial.rip (candidateArea l i.lookup j).base (asked cand)) t ∧
      Indexed l i code initial (sitePC initial.rip 28) t ∧ t.regs.r12 = (BitVec.ofNat 64 j.val) ∧
      t.regs.rbp = (BitVec.ofNat 64 (counted acc cand)) ∧
      (byteView t.mem) = (byteView s.mem) ∧ Guard initial t := by
  let u := pendingState initial.rip cand.state s
  have word : s.mem.readSize .q ((candidateArea l i.lookup j).base+104#64) = cand.state := by
    rw [byteView_read64]
    exact flag
  obtain ⟨path,cu⟩ := pending_run o.entry (h.toPinned.cursor o guard) node word (o.valid 28)
  have keep := travel_pendingState s initial.rip cand.state
  have pins : Indexed l i code initial (sitePC initial.rip (pendingNext cand.state)) u :=
    keep.pins h cu.pc
  have xPos : u.regs.r12 = (BitVec.ofNat 64 j.val) := keep.pos.trans idx
  have xTotal : u.regs.rbp = (BitVec.ofNat 64 acc) := keep.total.trans total
  have cg : Guard initial u := trivial
  cases hit : asked cand with
  | false =>
    have target : pendingNext cand.state = 28 := by
      change (cand.state == 1#64) = false at hit
      rw [pendingNext,hit]
      rfl
    rw [target] at pins
    rw [counted,hit,pendingEvents]
    simp only [Bool.false_eq_true,if_false,List.append_nil]
    exact ⟨u,path,pins,xPos,xTotal,rfl,cg⟩
  | true =>
    have target : pendingNext cand.state = 27 := by
      change (cand.state == 1#64) = true at hit
      rw [pendingNext,hit]
      rfl
    rw [target] at pins
    obtain ⟨last,cv⟩ := tally_run o.entry (pins.toPinned.cursor o cg)
    have bump := travel_tally u initial.rip
    rw [counted,hit]
    refine ⟨_,path.append last,bump.pins pins cv.pc,?_,?_,rfl,trivial⟩
    · exact xPos
    · change u.regs.rbp + 1#64 = BitVec.ofNat 64 (acc+1)
      rw [xTotal,next_word]

end Discv5.LookupAdvance.X86_64
