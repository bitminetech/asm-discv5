import ImportedProofs.Discv5RequestEnd.RISCV64Offset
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

def addressState (base : Address) (l : Layout) (k : Fin 4) (s : Machine) :=
  advanceData (table base l.state s) (sitePC base 55) .x20 (lookupArea l k).base

def addressTrace (base work : Address) :=
  tableTrace base work ++ [mark base 54]

theorem address_run (_o : Start p base l i book d code initial)
    (h : Pinned p base l code initial (sitePC base 50) s)
    (offset : s.regs.get? .x5 = some (slotOffset k))
    (state : (ramView p s).read64 (l.scratch.base+8) = l.state)
    (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 50)) (l.scratch.base+8)) :
    let t := addressState base l k s
    BodyReplay base (link initial) s (addressTrace base l.scratch.base) t ∧
      Located p base l code initial (lookupArea l k).base (sitePC base 55) t ∧ (ramView p t) = (ramView p s) := by
  let t := addressState base l k s
  let u := table base l.state s
  have word : mappedBytes (view p s) (l.scratch.base+8#64) 8 = l.state := by
    rw [← view_word]
    exact state
  obtain ⟨head,kept⟩ := table_run guard h.pc h.work grant word
  have root : u.regs.get? .x6 = some (l.state+238000) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have index : u.regs.get? .x5 = some (slotOffset k) := by
    unfold u table
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact offset
  have tail := locate_run (j := k) (guard u kept rfl) (read_put _ _ _) root index
  have step : Travel s t :=
    (((((Travel.advance _ _ _ _ (by decide)).trans
      (Travel.advance _ _ _ _ (by decide))).trans
      (Travel.advance _ _ _ _ (by decide))).trans
      (Travel.advance _ _ _ _ (by decide))).trans
      (Travel.advance _ _ _ _ (by decide)))
  exact ⟨head.append tail,⟨step.pins h (read_put _ _ _),
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)⟩,step.data p⟩

theorem active_test (_o : Start p base l i book d code initial)
    (h : Located p base l code initial q (sitePC base 55) s)
    (flag : (ramView p s).read64 (q+32) = i.lookup.active)
    (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 55)) (q+32)) :
    let t := activeState base i.lookup.active s
    BodyReplay base (link initial) s (activeTrace base q) t ∧
      Located p base l code initial q (sitePC base (activeNext i.lookup.active)) t ∧ (ramView p t) = (ramView p s) := by
  have word : mappedBytes (view p s) (q+32#64) 8 = i.lookup.active := by
    rw [← view_word]
    exact flag
  have path := (active_run guard h.pc h.loc grant word).1
  obtain ⟨move,loc⟩ := travel_active s base i.lookup.active
  have pins := move.pins h.toPinned (u := sitePC base (activeNext i.lookup.active)) (read_put _ _ _)
  exact ⟨path,⟨pins,loc.trans h.loc⟩,move.data p⟩

end Discv5.RequestEnd.RISCV64
