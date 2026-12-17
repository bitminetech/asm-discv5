import ImportedProofs.Discv5LookupAdvance.RISCV64Settle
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

def DistanceRegs (l : Layout) (i : Input) (j : Fin 16) (cand : Candidate) (s : Machine) :=
  s.regs.get? .x10 = some (parameters l i j cand).distances ∧
  s.regs.get? .x11 = some (parameters l i j cand).count

def RequestRegs (l : Layout) (i : Input) (j : Fin 16) (cand : Candidate) (s : Machine) :=
  s.regs.get? .x12 = some (parameters l i j cand).kind ∧
  s.regs.get? .x13 = some (parameters l i j cand).count ∧
  s.regs.get? .x14 = some (parameters l i j cand).distances

theorem pack_kind (l : Layout) (i : Input) (j : Fin 16) (cand : Candidate) :
    packedTag (BitVec.ofNat 64 i.lookup.val) = (parameters l i j cand).kind := by
  exact BitVec.or_comm _ _

theorem load_parameters (_o : Start p base l i peers d code initial)
    (h : Focus p base l i code initial j progress (sitePC base 54) s)
    (distance : DistanceRegs l i j cand s) (guard : Guard p base initial s) :
    let t := tagged base (BitVec.ofNat 64 i.lookup.val) (parameters l i j cand).distances (parameters l i j cand).count s
    BodyReplay base (link initial) s (tagTrace base) t ∧
      Focus p base l i code initial j progress (sitePC base 58) t ∧
      RequestRegs l i j cand t ∧ (ramView p t) = (ramView p s) := by
  obtain ⟨path,_⟩ := tag_run guard h.pc distance.1 distance.2 h.tag
  refine ⟨path,⟨⟨⟨⟨read_put _ _ _,?_,?_,?_,?_,h.frame,?_⟩,?_⟩,?_,?_,?_⟩,?_⟩,⟨?_,?_,?_⟩,rfl⟩
  · unfold tagged
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold tagged
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold tagged
    unfold fixedRegs
    iterate 8 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed
  · unfold tagged
    iterate 4 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold tagged
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.lookup
  · unfold tagged
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.tag
  · unfold tagged
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.posReg
  · unfold tagged
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.totalReg
  · unfold tagged
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.heldReg
  · unfold tagged
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.atNode
  · unfold tagged
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put,pack_kind l i j cand]
  · unfold tagged
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · unfold tagged
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]

end Discv5.LookupAdvance.RISCV64
