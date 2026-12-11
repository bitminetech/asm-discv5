import Proofs.Discv5NodeAddRISCV64FitsLease

namespace Discv5.NodeAdd.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem fits_grants {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (loans : FitsLoans p s t)
    (event : Discv5.IPFits.RISCV64.Event)
    (data : Discv5.IPFits.RISCV64.EventGranted p t event)
    (text : Discv5.IPFits.RISCV64.FetchGranted p (childPC base .fits) event) :
    EventGranted p s base (fitsAccess event) := by
  cases event with
  | caller e =>
    refine ⟨?_,?_,?_⟩
    · intro a w fetched i fit
      obtain ⟨code, allowed⟩ := text (a,w) fetched i fit
      exact ⟨fits_code_in (.inl code), allowed⟩
    · intro a w read i fit
      obtain ⟨own, allowed⟩ := data.1 a w read i fit
      exact ⟨own.elim (fits_data_readable entry loans)
        (fun stackOwn => ⟨stack s, by simp [readRegions], fits_stack_in loans stackOwn⟩), allowed⟩
    · intro a w write i fit
      obtain ⟨own, allowed⟩ := data.2 a w write i fit
      exact ⟨⟨stack s, by simp [writeRegions], fits_stack_in loans own⟩, allowed⟩
  | lan e =>
    refine ⟨?_,?_,?_⟩
    · intro a w fetched i fit
      obtain ⟨code, allowed⟩ := text (a,w) fetched i fit
      exact ⟨fits_code_in (.inr (.inl code)), allowed⟩
    · intro a w read i fit
      obtain ⟨own, allowed⟩ := data a w read i fit
      exact ⟨fits_data_readable entry loans own, allowed⟩
    · intro _ _ impossible
      cases impossible
  | «prefix» e =>
    refine ⟨?_,?_,?_⟩
    · intro a w fetched i fit
      obtain ⟨code, allowed⟩ := text (a,w) fetched i fit
      exact ⟨fits_code_in (.inr (.inr code)), allowed⟩
    · intro a w read i fit
      unfold fitsAccess prefixAccess at read
      obtain ⟨addr, found, eq⟩ := Option.map_eq_some_iff.mp read
      cases eq
      have zero : i = 0 := by omega
      subst i
      obtain ⟨own, allowed⟩ := data _ found
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        And.intro (fits_data_readable entry loans own) allowed
    · intro _ _ impossible
      cases impossible

end Discv5.NodeAdd.RISCV64
