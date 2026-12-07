import Proofs.Discv5ENRTextDecodeRISCV64Epilogue
import Proofs.Discv5ENRTextDecodeRISCV64Capacity

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (stackPointer)

theorem capacity_keeps_status (s : Machine) (base capacity needed : Address) :
    GPR.x10.get (capacityFinal s base capacity needed) = GPR.x10.get s := by
  have h1 : GPR.x10.get (capacityLoaded s base capacity) = GPR.x10.get s :=
    linear_get_other s .x6 .x10 capacity (base+190#64) (by decide)
  have h2 : GPR.x10.get (capacityHeader s base capacity) = GPR.x10.get s :=
    (linear_get_other (capacityLoaded s base capacity) .x17 .x10 24 (base+192#64) (by decide)).trans h1
  have h3 : GPR.x10.get (capacityFirst s base capacity) = GPR.x10.get s :=
    (capacity_branch_keeps _ _ _ _ _).trans h2
  have h4 : GPR.x10.get (capacityPayload s base capacity) = GPR.x10.get s :=
    (linear_get_other (capacityFirst s base capacity) .x6 .x10 (capacity-24#64) (base+198#64) (by decide)).trans h3
  unfold capacityFinal
  split
  · exact h3
  · exact (capacity_branch_keeps _ _ _ _ _).trans h4

theorem finish_invalid_alphabet {p : Placement} {initial s : Machine} {base index length text link : Address}
    {bytes : List (BitVec 8)} (entry : ValidationScanGrant p base length text s index bytes)
    (invalid : bytes.mapM alphabet = none) (status : GPR.x10.get s = some 5)
    (returnGrant : ∀ t steps, RunsFor base steps s t → t.regs.get? .PC = some (base+326#64) →
      t.mem = s.mem → ReturnGrant p initial t base link) :
    ∃ steps ≤ 17 * bytes.length + 16, ∃ final, RunsFor base steps s final ∧
      final.regs.get? .PC = some link ∧ final.regs.get? .x2 = some (stackPointer initial) ∧
      final.regs.get? .x10 = some 5 ∧ final.mem = s.mem ∧ SavedPreserved initial final := by
  obtain ⟨n,bound,t,run,mem,status',pc⟩ := validation_scan entry
  rw [invalid] at pc
  have ended : t.regs.get? .PC = some (base+326#64) := pc
  have retGrant := returnGrant t n run ended mem
  have result := call_epilogue retGrant
  exact ⟨n+15,by omega,_,run.trans result.1,result.2.1,result.2.2.1,
    result.2.2.2.1.trans (status'.trans status),result.2.2.2.2.trans mem,
    fun i fit => returned_saved i fit (retGrant.knownSaved i fit)⟩

theorem finish_small_buffer {p : Placement} {initial s : Machine} {base output capacity needed link : Address}
    (entry : CapacityGrant p s base output capacity) (decoded : GPR.x5.get s = some needed)
    (short : capacity.toNat < 24 + needed.toNat) (status : GPR.x10.get s = some 1)
    (returnGrant : (capacityFinal s base capacity needed).regs.get? .PC = some (base+326#64) →
      (capacityFinal s base capacity needed).mem = s.mem → ReturnGrant p initial (capacityFinal s base capacity needed) base link) :
    ∃ steps ≤ 20, ∃ final, RunsFor base steps s final ∧
      final.regs.get? .PC = some link ∧ final.regs.get? .x2 = some (stackPointer initial) ∧
      final.regs.get? .x10 = some 1 ∧ final.mem = s.mem ∧ SavedPreserved initial final := by
  obtain ⟨⟨n,bound,run⟩,mem,pc⟩ := capacity_test entry decoded
  rw [if_pos short] at pc
  have retGrant := returnGrant pc mem
  have result := call_epilogue retGrant
  have status' := (capacity_keeps_status s base capacity needed).trans status
  exact ⟨n+15,by omega,_,run.trans result.1,result.2.1,result.2.2.1,
    result.2.2.2.1.trans status',result.2.2.2.2.trans mem,
    fun i fit => returned_saved i fit (retGrant.knownSaved i fit)⟩

end Discv5.ENRTextDecode.RISCV64
