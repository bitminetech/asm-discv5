import Proofs.Discv5PacketEncodeRISCV64Saved
import Proofs.Discv5PacketEncodeRISCV64Verdict

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement advanceData stackPointer snapshot view)

set_option maxRecDepth 36000
set_option maxHeartbeats 2200000

variable {linked : LinkedImage} {p : Placement} {base stop : Address} {s t : Machine}

def invalidStatus (s : Machine) (base : Address) := advanceData s (base+498#64) .x10 6#64

theorem invalid_path (region : RouteReady linked p s base stop) (prior : Routing s t)
    (pc : t.regs.get? .PC = some (sitePC linked base 158)) :
    BodyReplay linked base stop t [(t,siteAt linked 158)] (invalidStatus t base) ∧
    (invalidStatus t base).regs.get? .PC = some (sitePC linked base 159) ∧
    (invalidStatus t base).regs.get? .x10 = some 6#64 ∧ Routing s (invalidStatus t base) := by
  have run := add_register_immediate (region _ prior) 158 pc (.Regidx 0) (.Regidx 10) 6 0 rfl rfl
  rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
  exact ⟨run,read_put _ _ _,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
    .data prior _ .x10 _ (by decide)⟩

theorem saved_at_exit {initial : Machine} (entry : SaveEntry linked p initial base (link initial))
    (distinct : DistinctSlots p initial) (head key dest msg out flag : Address)
    (prior : Routing (inputs (pushState p initial base 13) base head key dest msg out flag) t) :
    t.regs.get? .x2 = some (stack initial).base ∧ t.mem = (pushState p initial base 13).mem ∧
    ∀ i < 13, mappedBytes (view p t) (slotAddress initial i) 8 = snapshot initial i := by
  let start := pushState p initial base 13
  obtain ⟨_,_,_,_,_,_,_,ptr,mem⟩ := input_abi start base head key dest msg out flag
  have sp : start.regs.get? .x2 = some (stack initial).base := push_sp p initial base 13
  have same : t.mem = start.mem := prior.memory.trans mem
  refine ⟨(prior.keeps .x2 (by decide)).trans (ptr.trans sp),same,?_⟩
  apply saved_after entry distinct
  intro i _ j _
  rw [same]

end Discv5.PacketEncode.RISCV64
