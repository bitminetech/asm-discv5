import ImportedProofs.Discv5RequestEnd.RISCV64Inspect
noncomputable section

namespace Discv5.RequestEnd.RISCV64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem reply_code (i : Input) : replyCode i.success = answer i := by
  simp only [replyCode,answer,beq_iff_eq]
  rfl

theorem selection (s : Machine) (base ok : Address) :
    let t := selected base ok s
    Carry s t ∧ Travel s t ∧ t.regs.get? .PC = some (sitePC base 64) ∧
      t.regs.get? .x5 = some (replyCode ok) := by
  let u := selecting base ok s
  have c : Carry s u :=
    ((Carry.refl s).advance (sitePC base 62) .x5 3 (.inl rfl)).store
      (sitePC base (selectGateTarget ok)) rfl
  have h : Travel s u :=
    (Travel.advance s (sitePC base 62) .x5 3 (by decide)).trans (Travel.branch _ _)
  dsimp only [selected,replyCode]
  split
  · rename_i eq
    refine ⟨c,h,?_,?_⟩
    · unfold selecting selectGateState selectGateTarget
      rw [if_pos eq]
      exact read_put _ _ _
    · unfold selecting selectGateState branchState advanceData
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        read_put_other _ _ _ _ (by decide),read_put]
  · exact ⟨c.advance _ _ _ (.inl rfl),h.trans (Travel.advance _ _ _ _ (by decide)),
      read_put _ _ _,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)⟩

theorem choose_reply (o : Start p base l i book d code initial)
    (h : Located p base l code initial (lookupArea l i.lookup.lookup).base (sitePC base 61) s)
    (arg : s.regs.get? .x10 = some q) (guard : Guard p base initial s) :
    let t := selected base i.success s
    BodyReplay base (link initial) s (selectTrace base i.success) t ∧
      Located p base l code initial (lookupArea l i.lookup.lookup).base (sitePC base 64) t ∧
      t.regs.get? .x10 = some q ∧
      t.regs.get? .x5 = some (answer i) ∧ (ramView p t) = (ramView p s) := by
  have path := (select_run guard h.pc (h.status.trans (congrArg some o.ok))).1
  obtain ⟨c,step,pc,value⟩ := selection s base i.success
  rw [reply_code] at value
  exact ⟨path,⟨step.pins h.toPinned pc,
    (c.reg .x20 (by decide) (by decide) (by decide) (by decide)).trans h.loc⟩,
    (c.reg .x10 (by decide) (by decide) (by decide) (by decide)).trans arg,value,step.data p⟩

end Discv5.RequestEnd.RISCV64
