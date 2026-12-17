import ImportedProofs.Discv5RequestEnd.RISCV64Good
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

def counted (base : Address) (v : BitVec 8) (s : Machine) :=
  increment base v (failureState base v s)

def countTrace (base q : Address) :=
  failureTrace base q ++ [mark base 33]

theorem count_run {v : BitVec 8} (_o : Start p base l i book d code initial)
    (h : Located p base l code initial q (sitePC base 32) s)
    (byte : (ramView p s).read8 (q+107) = v)
    (guard : Guard p base initial s)
    (grant : ByteRead p (put s .nextPC (fallPC base 32)) (q+107)) :
    let t := (counted base v s)
    BodyReplay base (link initial) s (countTrace base q) t ∧
      Located p base l code initial q (sitePC base 34) t ∧
      t.regs.get? .x5 = some (raised v) ∧ (ramView p t) = (ramView p s) := by
  let t := (counted base v s)
  let u := failureState base v s
  have word : mappedBytes (view p s) (q+107#64) 1 = v := byte
  have head := failure_run (guard _ (.refl s) rfl) h.pc h.loc grant word
  have kept : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have tail := increment_run (v := v) (guard u kept rfl) (read_put _ _ _)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  have step : Travel s t :=
    (Travel.advance _ _ _ _ (by decide)).trans (Travel.advance _ _ _ _ (by decide))
  have loc : t.regs.get? .x20 = some q := by
    unfold t counted failureState increment
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.loc
  exact ⟨head.append tail,⟨step.pins h.toPinned (read_put _ _ _),loc⟩,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),step.data p⟩

theorem read_clock (_o : Start p base l i book d code initial)
    (h : Located p base l code initial q (sitePC base 35) s)
    (value : (ramView p s).read64 (l.scratch.base+24) = i.now)
    (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 35)) (l.scratch.base+24)) :
    let t := (clockState base i.now s)
    BodyReplay base (link initial) s (clockTrace base l.scratch.base) t ∧
      Located p base l code initial q (sitePC base 36) t ∧
      t.regs.get? .x6 = some i.now ∧
      t.regs.get? .x5 = s.regs.get? .x5 ∧ (ramView p t) = (ramView p s) := by
  let t := (clockState base i.now s)
  have word : mappedBytes (view p s) (l.scratch.base+24#64) 8 = i.now := by
    rw [← view_word]
    exact value
  have path := clock_run (guard _ (.refl s) rfl) h.pc h.work grant word
  have step : Travel s t := Travel.advance _ _ _ _ (by decide)
  exact ⟨path,⟨step.pins h.toPinned (read_put _ _ _),(advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.loc⟩,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),advance_other _ _ _ _ _ (by decide) (by decide) (by decide),step.data p⟩

end Discv5.RequestEnd.RISCV64
