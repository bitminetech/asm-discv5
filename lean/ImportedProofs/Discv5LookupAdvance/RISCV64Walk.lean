import ImportedProofs.Discv5LookupAdvance.RISCV64Begin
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

structure Travel (s t : Machine) : Prop where
  sp : t.regs.get? .x2 = s.regs.get? .x2
  work : t.regs.get? .x26 = s.regs.get? .x26
  fixed : fixedRegs t = fixedRegs s
  live : Known s → Known t
  mem : t.mem = s.mem
  lookup : t.regs.get? .x9 = s.regs.get? .x9
  tag : t.regs.get? .x22 = s.regs.get? .x22

theorem Travel.pins {q u : Address} (step : Travel s t)
    (h : Indexed p base l i code initial q s) (atPC : t.regs.get? .PC = some u) :
    Indexed p base l i code initial u t := by
  refine ⟨⟨atPC,step.sp.trans h.sp,step.work.trans h.work,
    step.fixed.trans h.fixed,step.live h.live,?_,step.lookup.trans h.lookup⟩,step.tag.trans h.tag⟩
  have viewEq : ramView p t = ramView p s := by unfold ramView view; rw [step.mem]
  rw [viewEq]
  exact h.frame

theorem Travel.data (step : Travel s t) (p : Placement) :
    (ramView p t) = (ramView p s) := by
  unfold ramView view; rw [step.mem]

theorem Travel.trans {u : Machine} (x : Travel s t) (y : Travel t u) : Travel s u :=
  ⟨y.sp.trans x.sp,y.work.trans x.work,y.fixed.trans x.fixed,fun h => y.live (x.live h),
    y.mem.trans x.mem,y.lookup.trans x.lookup,y.tag.trans x.tag⟩

theorem next_word (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n+1) := by
  rw [BitVec.ofNat_add]

theorem node_address (l : Layout) (k : Fin 4) (r : Fin 16) :
    BitVec.ofNat 64 (r.val*112)+(lookupArea l k).base+56 =
      (candidateArea l k r).base := by
  rw [← node_base]
  rw [BitVec.add_comm (BitVec.ofNat 64 (r.val*112))]
  change (lookupArea l k).base+_+56 = (lookupArea l k).base+BitVec.ofNat 64 (56+112*r.val)
  rw [Nat.add_comm 56,Nat.mul_comm 112,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

end Discv5.LookupAdvance.RISCV64
