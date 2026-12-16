import Proofs.Discv5NodesRecordRISCV64Select
import Proofs.Discv5NodesRecordReturn

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (pushState advanceData OwnsPhysical)
open Discv5.NodeAdd.RISCV64 (branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000



def OuterByte (l : Layout) (p : Placement) (physical : Address) :=
  ∀ a, physical = p.physical a → Outside l a

structure ReturnLoad (l : Layout) (p : Placement) (base : Address) (s : Machine) : Prop where
  code : ∀ a, (callerCode base).Contains a → OuterByte l p (p.physical a)
  saved : ∀ a, (stack s).Contains a → OuterByte l p (p.physical a)

structure Retained (l : Layout) (p : Placement) (base : Address) (s u : Machine) : Prop where
  cells : ∀ a : Address, OuterByte l p a → u.mem[a.toNat]? = (pushState p s base 13).mem[a.toNat]?

variable {l : Layout} {s u : Machine} {base : Address} {p : Placement}

theorem Retained.image (keep : Retained l p base s u) (h : HeaderEntry l p s base)
    (loan : ReturnLoad l p base s) : ImageMapped (view p u) base linkedBytes := by
  have loaded := (ready_after_save h.save (setup h.save).2).loaded
  intro i hi
  have inside : (callerCode base).Contains (base + BitVec.ofNat 64 i) := by
    apply offset_in_region h.save.callerValid
    change i < 442 at hi
    change i < 444
    omega
  exact (congrArg (fun o : Option (BitVec 8) => o.getD 0) (keep.cells _ (loan.code _ inside))).trans (loaded i hi)

theorem resume_exit (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (keep : Retained l p base s u) (pc : u.regs.get? .PC = some (sitePC base 133))
    (live : Live p s u) (sp : u.regs.get? .x2 = some l.childSP) :
    ∃ t, BodyReplay base (link s) u (exitTrace s base) t ∧ Live p s t ∧ t.mem = u.mem ∧
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x10 = u.regs.get? .x10 ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) := by
  have post := h.restore live (keep.image h loan) (fun a inside => keep.cells _ (loan.saved a inside))
  have stackEq : l.childSP = (stack s).base := by
    rw [Layout.childSP,h.target,stack,h.sp]; rfl
  rw [stackEq] at sp
  obtain ⟨t,run,frame,rest⟩ := finish h.save post pc sp
  exact ⟨t,run,after_restore live frame.stable,rest⟩

end Discv5.NodesRecord.RISCV64
