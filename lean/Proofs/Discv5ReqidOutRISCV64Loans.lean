import Proofs.Discv5ReqidOutRISCV64Fetch
import Proofs.Discv5ByteEqualRISCV64Fetch
import Proofs.Discv5RequestMatchRISCV64Loans

noncomputable section

namespace Discv5.ReqidOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)
open Discv5.RequestMatch.RISCV64 (mappedBytes_equal)

theorem source_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) : (source s).toNat = (scratch s).toNat + 0x40 := by
  have cap := entry.scratchValid
  unfold destinationOffset at cap
  unfold source sourceOffset
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x40 < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem destination_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (destination s).toNat = (scratch s).toNat + 0x2b08 := by
  have cap := entry.scratchValid
  unfold destinationOffset at cap
  unfold destination destinationOffset
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x2b08 < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem length_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (lengthAddress s).toNat = (scratch s).toNat + 0x48 := by
  have cap := entry.scratchValid
  unfold destinationOffset at cap
  unfold lengthAddress lengthOffset
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x48 < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem input_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) : (input p s).Valid := by
  change (source s).toNat + (length p s).toNat ≤ 2^64
  rw [source_nat entry]
  have cap := entry.scratchValid
  have bound := entry.lengthBound
  unfold destinationOffset at *
  simp only [requestIdCapacity_eq] at *
  omega

theorem length_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) : (lengthLoan s).Valid := by
  change (lengthAddress s).toNat + 8 ≤ 2^64
  rw [length_nat entry]
  have cap := entry.scratchValid
  unfold destinationOffset at cap
  omega

theorem output_nowrap {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (output p s).base.toNat + (output p s).size < 2^64 := by
  change (destination s).toNat + (encoded p s).length < 2^64
  rw [destination_nat entry]
  exact entry.scratchValid

theorem input_output {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) : (input p s).Disjoint (output p s) := by
  intro a read write
  have r : a.toNat < (source s).toNat + (length p s).toNat := read.2
  have w : (destination s).toNat ≤ a.toNat := write.1
  rw [source_nat entry] at r
  rw [destination_nat entry] at w
  have n := entry.lengthBound
  rw [requestIdCapacity_eq] at n
  omega

theorem length_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Span (lengthLoan s) (lengthAddress s) 8 :=
  fun i hi => region_contains_offset (lengthLoan s) (length_valid entry) i hi

theorem Frame.data {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) {address : Address} (inside : InputData p s address) :
    (view p t).byteAt address = (view p s).byteAt address := by
  have unchanged := frame.outside (p.physical address) (fun ⟨other, loan, equal⟩ =>
    loan.elim
      (fun inStack => entry.platform.disjoint address other (.inr (.inl inside)) inStack equal)
      (fun inOutput => entry.platform.separateOutput address other (.inr inside) inOutput equal))
  exact congrArg (fun x : Option (BitVec 8) => x.getD 0) unchanged

theorem Frame.lengthWord {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) :
    mappedBytes (view p t) (lengthAddress s) 8 = length p s := by
  apply mappedBytes_equal
  intro i hi
  exact frame.data entry (.inl (length_span entry i hi))

theorem readBytes_agree {p : Placement} {s t : Machine} (address : Address) (n : Nat)
    (agree : ∀ i < n, (view p s).byteAt (address + BitVec.ofNat 64 i) =
      (view p t).byteAt (address + BitVec.ofNat 64 i)) :
    RLPBytes.RISCV64.readBytes (layout p) s address n =
      RLPBytes.RISCV64.readBytes (layout p) t address n := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih =>
    have head : (view p s).byteAt address = (view p t).byteAt address := by
      simpa using agree 0 (by omega)
    change (view p s).byteAt address :: RLPBytes.RISCV64.readBytes (layout p) s (address + 1) n =
      (view p t).byteAt address :: RLPBytes.RISCV64.readBytes (layout p) t (address + 1) n
    rw [head]
    congr 1
    apply ih
    intro i hi
    rw [BitVec.add_assoc]
    change (view p s).byteAt (address + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)) =
      (view p t).byteAt (address + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i))
    simpa only [BitVec.ofNat_add] using agree (1 + i) (by omega)

theorem Frame.identifier {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) :
    RLPBytes.RISCV64.readBytes (layout p) t (source s) (length p s).toNat = identifier p s := by
  apply readBytes_agree
  intro i hi
  exact frame.data entry (.inr (region_contains_offset (input p s) (input_valid entry) i hi))

end Discv5.ReqidOut.RISCV64
