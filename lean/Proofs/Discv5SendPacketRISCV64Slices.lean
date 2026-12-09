import Proofs.Discv5SendPacketRISCV64ActionStack

namespace Discv5.SendPacket.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RequestMessage.RISCV64 (regionSpan contains_index aligned_add)

def destinationEndpoint (p : Placement) (s : Machine) : Region :=
  ⟨(outputRegion p s).base + BitVec.ofNat 64 endpointOffset, 32⟩

def destinationData (p : Placement) (s : Machine) : Region :=
  ⟨(outputRegion p s).base + BitVec.ofNat 64 dataOffset, packetLength p s⟩

theorem rounded_ge (n : Nat) : dataOffset + n ≤ length n := by
  unfold length dataOffset
  omega

theorem slice_valid {r : Region} (valid : r.Valid) {offset width : Nat} (within : offset + width ≤ r.size) :
    (⟨r.base + BitVec.ofNat 64 offset, width⟩ : Region).Valid := by
  have bound : r.base.toNat + r.size ≤ 2^64 := valid
  by_cases empty : width = 0
  · subst width
    exact Nat.le_of_lt (r.base + BitVec.ofNat 64 offset).isLt
  · change (r.base + BitVec.ofNat 64 offset).toNat + width ≤ 2^64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem slice_subset {r : Region} (valid : r.Valid) {offset width : Nat} (within : offset + width ≤ r.size)
    {addr : Address} (byte : (⟨r.base + BitVec.ofNat 64 offset, width⟩ : Region).Contains addr) :
    r.Contains addr := by
  obtain ⟨i, fits, eq⟩ := contains_index byte
  rw [eq]
  exact regionSpan valid within i fits

theorem record_valid {p : Placement} {s : Machine} {actual : Nat} {base : Address} (entry : Entry p actual s base) :
    (recordLoan p s).Valid := by
  have h := entry.scratchExtent
  have count := entry.cacheLimit
  change (Discv5.Action.RISCV64.argScratch s + 6776#64 + 24#64).toNat + packetLength p s ≤ 2^64
  rw [BitVec.add_assoc, show 6776#64 + 24#64 = 6800#64 from rfl, BitVec.toNat_add]
  change ((Discv5.Action.RISCV64.argScratch s).toNat + 6800) % 2^64 + packetLength p s ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem id_slice {p : Placement} {s : Machine} {base : Address} {actual : Nat}
    (entry : Entry p actual s base) (fits : Fits p s) :
    (destinationEndpoint p s).Valid ∧ ∀ a, (destinationEndpoint p s).Contains a → (outputRegion p s).Contains a := by
  have valid := (action_output_grant entry fits).2.1
  have bound : endpointOffset + 32 ≤ (outputRegion p s).size := by
    have := rounded_ge (packetLength p s)
    change 56 + packetLength p s ≤ length (packetLength p s) at this
    change 48 ≤ length (packetLength p s)
    omega
  exact ⟨slice_valid valid bound, fun _ byte => slice_subset valid bound byte⟩

theorem data_slice {p : Placement} {s : Machine} {base : Address} {actual : Nat}
    (entry : Entry p actual s base) (fits : Fits p s) :
    (destinationData p s).Valid ∧ ∀ a, (destinationData p s).Contains a → (outputRegion p s).Contains a := by
  have valid := (action_output_grant entry fits).2.1
  have bound : dataOffset + packetLength p s ≤ (outputRegion p s).size := rounded_ge _
  exact ⟨slice_valid valid bound, fun _ byte => slice_subset valid bound byte⟩

theorem length_slot {p : Placement} {s : Machine} {base : Address} {actual : Nat}
    (entry : Entry p actual s base) (fits : Fits p s) :
    Span (outputRegion p s) ((outputRegion p s).base + BitVec.ofNat 64 lengthOffset) 8 ∧
      ((outputRegion p s).base + BitVec.ofNat 64 lengthOffset).toNat % 8 = 0 := by
  obtain ⟨_, valid, aligned⟩ := action_output_grant entry fits
  have bound := rounded_ge (packetLength p s)
  change 56 + packetLength p s ≤ length (packetLength p s) at bound
  refine ⟨regionSpan valid (by change 56 ≤ length (packetLength p s); omega), ?_⟩
  exact aligned_add aligned (n := lengthOffset) (by decide) (by decide)

end Discv5.SendPacket.RISCV64
