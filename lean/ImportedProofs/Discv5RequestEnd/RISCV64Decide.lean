import ImportedProofs.Discv5RequestEnd.RISCV64Bad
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

def tested (base : Address) (v : BitVec 8) (s : Machine) :=
  liveTestState base (v.zeroExtend 64) (liveState base v s)

def testedTrace (base q : Address) :=
  liveTrace base q ++ liveTestTrace base

private theorem tested_pc : ∀ v : BitVec 8,
    liveTestTarget (v.zeroExtend 64) = if v = 0 then 41 else 39 := by
  decide +kernel

theorem test_life (_o : Start p base l i book d code initial)
    (h : Located p base l code initial (peerBase i n) (sitePC base 37) s)
    (arg : s.regs.get? .x5 = some (raised (i.peers n).failures))
    (value : (ramView p s).read8 ((peerBase i n)+106) = (i.peers n).live)
    (guard : Guard p base initial s)
    (read : ByteRead p (put s .nextPC (fallPC base 37)) ( (peerBase i n)+106)) :
    let t := tested base (i.peers n).live s
    BodyReplay base (link initial) s (testedTrace base (peerBase i n)) t ∧
      Located p base l code initial (peerBase i n) (sitePC base (if (i.peers n).live = 0 then 41 else 39)) t ∧
      t.regs.get? .x5 = some (raised (i.peers n).failures) ∧ (ramView p t) = (ramView p s) := by
  let t := tested base (i.peers n).live s
  rw [← tested_pc]
  let u := liveState base (i.peers n).live s
  have word : mappedBytes (view p s) ((peerBase i n)+106#64) 1 = (i.peers n).live := value
  have head := live_run (guard _ (.refl s) rfl) h.pc h.loc read word
  have kept : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have tail := (liveTest_run (s := u) (answer := (i.peers n).live.zeroExtend 64)
    (fun w hw eq => guard w (kept.trans hw) eq) (read_put _ _ _)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))).1
  have move : Travel s t :=
    (Travel.advance _ _ _ _ (by decide)).trans (Travel.branch _ _)
  have c : Carry s t := ((Carry.refl s).advance (sitePC base 38) .x6
    ((i.peers n).live.zeroExtend 64) (.inr rfl)).store (sitePC base (liveTestTarget ((i.peers n).live.zeroExtend 64))) rfl
  have reg : t.regs.get? .x5 = s.regs.get? .x5 := by
    unfold t tested liveTestState branchState liveState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  exact ⟨head.append tail,⟨move.pins h.toPinned (read_put _ _ _),
    (c.reg .x20 (by decide) (by decide) (by decide) (by decide)).trans h.loc⟩,reg.trans arg,move.data p⟩

theorem test_limit (_o : Start p base l i book d code initial)
    (h : Located p base l code initial (peerBase i n) (sitePC base 39) s)
    (arg : s.regs.get? .x5 = some (raised (i.peers n).failures)) (guard : Guard p base initial s) :
    let t := thresholdState base (i.peers n).failures s
    BodyReplay base (link initial) s (thresholdTrace base) t ∧
      Located p base l code initial (peerBase i n) (sitePC base (thresholdTarget (i.peers n).failures)) t ∧
      (ramView p t) = (ramView p s) := by
  let t := thresholdState base (i.peers n).failures s
  have path := (threshold_run guard h.pc arg).1
  have step : Travel s t := (Travel.advance _ _ _ _ (by decide)).trans (Travel.branch _ _)
  have loc : t.regs.get? .x20 = some (peerBase i n) := by
    unfold t thresholdState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.loc
  exact ⟨path,⟨step.pins h.toPinned (read_put _ _ _),loc⟩,step.data p⟩

end Discv5.RequestEnd.RISCV64
