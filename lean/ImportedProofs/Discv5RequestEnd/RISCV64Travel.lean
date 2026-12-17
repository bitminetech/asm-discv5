import ImportedProofs.Discv5RequestEnd.RISCV64Boot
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

structure Travel (s t : Machine) : Prop where
  sp : t.regs.get? .x2 = s.regs.get? .x2
  work : t.regs.get? .x26 = s.regs.get? .x26
  fixed : fixedRegs t = fixedRegs s
  live : Known s → Known t
  mem : t.mem = s.mem
  target : t.regs.get? .x9 = s.regs.get? .x9
  status : t.regs.get? .x18 = s.regs.get? .x18

theorem Travel.pins {q u : Address} (step : Travel s t)
    (h : Pinned p base l code initial q s) (atPC : t.regs.get? .PC = some u) :
    Pinned p base l code initial u t := by
  refine ⟨atPC,step.sp.trans h.sp,step.work.trans h.work,
    step.fixed.trans h.fixed,step.live h.live,?_,step.target.trans h.target,step.status.trans h.status⟩
  have viewEq : ramView p t = ramView p s := by unfold ramView view; rw [step.mem]
  rw [viewEq]
  exact h.frame

theorem Travel.data (step : Travel s t) (p : Placement) :
    (ramView p t) = (ramView p s) := by
  unfold ramView view; rw [step.mem]

theorem Travel.branch (s : Machine) (pc : Address) : Travel s (branchState s pc) := by
  have h : Carry s (branchState s pc) := (Carry.refl s).store pc rfl
  exact ⟨h.reg .x2 (by decide) (by decide) (by decide) (by decide),
    h.reg .x26 (by decide) (by decide) (by decide) (by decide),
    h.fixed,
    h.known,
    rfl,
    h.reg .x9 (by decide) (by decide) (by decide) (by decide),
    h.reg .x18 (by decide) (by decide) (by decide) (by decide)⟩

theorem Travel.trans {u : Machine} (h : Travel s t) (k : Travel t u) : Travel s u :=
  ⟨k.sp.trans h.sp,k.work.trans h.work,k.fixed.trans h.fixed,fun known => k.live (h.live known),
    k.mem.trans h.mem,k.target.trans h.target,k.status.trans h.status⟩

theorem Travel.advance (s : Machine) (pc : Address) (r : Register) (v : RegisterType r)
    (allowed : r ∈ [Register.x5,.x6,.x17,.x19,.x20]) :
    Travel s (advanceData s pc r v) := by
  have unchanged (z : Register) (keep : z ∉ [Register.x5,.x6,.x17,.x19,.x20])
      (n : z ≠ .nextPC) (p : z ≠ .PC) :
      (advanceData s pc r v).regs.get? z = s.regs.get? z := by
    have ne : z ≠ r := by intro eq; exact keep (eq.symm ▸ allowed)
    rw [advance_other _ _ _ _ _ (by assumption) (by assumption) (by assumption)]
  exact ⟨unchanged .x2 (by decide) (by decide) (by decide),
    unchanged .x26 (by decide) (by decide) (by decide),
    Prod.ext (unchanged .x3 (by decide) (by decide) (by decide)) (unchanged .x4 (by decide) (by decide) (by decide)),
    fun h => h.advance _ _ _,
    rfl,
    unchanged .x9 (by decide) (by decide) (by decide),
    unchanged .x18 (by decide) (by decide) (by decide)⟩

theorem travel_checkPeer (s : Machine) (base : Address) (v : BitVec 8) :
    Travel s (checkPeerState base v s) ∧
    (checkPeerState base v s).regs.get? .x19 = s.regs.get? .x19 := by
  refine ⟨(Travel.advance _ _ _ _ (by decide)).trans (Travel.branch _ _),?_⟩
  unfold checkPeerState branchState
  rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
    advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_lookup (s : Machine) (base : Address) (v : BitVec 8) :
    Travel s (lookupState base v s) ∧
    (lookupState base v s).regs.get? .x19 = s.regs.get? .x19 := by
  refine ⟨(Travel.advance _ _ _ _ (by decide)).trans (Travel.branch _ _),?_⟩
  unfold lookupState branchState
  rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
    advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem travel_node_findResult (s : Machine) (base : Address) (v : Address) :
    Travel s (node_findResultState base v s) ∧
    (node_findResultState base v s).regs.get? .x10 = s.regs.get? .x10 := by
  refine ⟨(Travel.branch _ _),?_⟩
  unfold node_findResultState branchState
  rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]

theorem travel_candidate_findResult (s : Machine) (base : Address) (v : Address) :
    Travel s (candidate_findResultState base v s) ∧
    (candidate_findResultState base v s).regs.get? .x10 = s.regs.get? .x10 := by
  refine ⟨(Travel.branch _ _),?_⟩
  unfold candidate_findResultState branchState
  rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]

theorem travel_status (s : Machine) (base : Address) (v : Address) :
    Travel s (statusState base v s) ∧
    (statusState base v s).regs.get? .x20 = s.regs.get? .x20 := by
  refine ⟨(Travel.branch _ _),?_⟩
  unfold statusState branchState
  rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]

theorem travel_active (s : Machine) (base : Address) (v : Address) :
    Travel s (activeState base v s) ∧
    (activeState base v s).regs.get? .x20 = s.regs.get? .x20 := by
  refine ⟨(Travel.advance _ _ _ _ (by decide)).trans (Travel.branch _ _),?_⟩
  unfold activeState branchState
  rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
    advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

end Discv5.RequestEnd.RISCV64
