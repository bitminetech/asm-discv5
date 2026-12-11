import Proofs.Discv5NodeAddRISCV64Readback
import Proofs.Discv5NodeAddRISCV64Endpoint

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SetEndpoint.RISCV64 (mappedBytes_congr_at)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

def SavedImage (p : Placement) (initial current : Machine) : Prop :=
  ∀ i < 13, mappedBytes (view p current) (savedSlot initial i) 8 = snapshot initial i

theorem endpoint_entered_saved {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    SavedImage p s (endpointEntered p s base) := by
  intro i fit
  exact saved_word entry ((endpoint_entered_memory p s base).trans (push_mem p s base 13)) i fit

theorem stack_slot_nat {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) {i j : Nat} (fit : i < 13) (byte : j < 8) :
    (savedSlot s i + BitVec.ofNat 64 j).toNat = (localStack s).base.toNat + (8 * i + j) := by
  have valid := local_stack_valid entry
  change (localStack s).base.toNat + 144 ≤ 2^64 at valid
  unfold savedSlot
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 8 * i + j < 2^64 by omega),
    Nat.mod_eq_of_lt (show (localStack s).base.toNat + (8 * i + j) < 2^64 by omega)]

theorem endpoint_saved {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (outside : ∀ physical,
      ¬Discv5.ENREndpoint.RISCV64.Owned (endpointPlacement p (endpointEntered p s base)) (endpointBuffer s).base physical →
      t.mem[physical.toNat]? = (endpointEntered p s base).mem[physical.toNat]?) :
    SavedImage p s t := by
  intro i fit
  apply Eq.trans _ (endpoint_entered_saved entry i fit)
  apply mappedBytes_congr_at
  intro j byte
  apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
  apply outside
  rintro ⟨address, belongs, aliases⟩
  have stack := (spill_slot entry i fit).1 j byte
  have writable : Writable p s (savedSlot s i + BitVec.ofNat 64 j) :=
    ⟨NodeAdd.RISCV64.stack s, by simp [writeRegions], stack⟩
  have extent := local_stack_valid entry
  change (localStack s).base.toNat + 144 ≤ 2^64 at extent
  have off : (endpointBuffer s).base.toNat = (localStack s).base.toNat + 112 := by
    change ((localStack s).base + 112#64).toNat = _
    rw [BitVec.toNat_add]
    change ((localStack s).base.toNat + 112) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have distinct : address ≠ savedSlot s i + BitVec.ofNat 64 j := by
    intro same
    have lower := belongs.1
    change (endpointBuffer s).base.toNat ≤ address.toNat at lower
    rw [same, off, stack_slot_nat entry fit byte] at lower
    omega
  exact entry.platform.backingSeparate _ _ distinct (endpoint_output entry belongs) (.inr writable) aliases

end Discv5.NodeAdd.RISCV64
