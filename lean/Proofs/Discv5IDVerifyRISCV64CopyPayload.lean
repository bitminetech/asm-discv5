import Proofs.Discv5IDVerifyRISCV64CopySequence
import Proofs.Discv5IDVerifyOctets

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement pointer output outputBacking)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open AES128GHASH.RV64 (octets)

private theorem octets_of_cell_equal {before after : Arm64.Memory} {src dst : Addr} {n : Nat}
    (bytes : ∀ i < n, after.read8 (dst + BitVec.ofNat 64 i) = before.read8 (src + BitVec.ofNat 64 i)) :
    octets after dst n = octets before src n := by
  apply List.ext_getElem
  · simp [octets]
  · intro i fit _
    have inside : i < n := by simpa [octets] using fit
    simp [octets, bytes i inside]

/-- Source bytes from the caller's shared view and an exclusive write of one payload window. -/
structure PayloadWrite (s t : CPU) (observed : Addr → Prop) (dst src : Addr) (count : Nat) : Prop where
  write : ∀ i < count, t.mem.read8 (dst + BitVec.ofNat 64 i) = s.mem.read8 (src + BitVec.ofNat 64 i)
  frame : ∀ a, observed a → (∀ i < count, a ≠ dst + BitVec.ofNat 64 i) →
    t.mem.read8 a = s.mem.read8 a

theorem PayloadWrite.copied {s t : CPU} {observed : Addr → Prop} {dst src : Addr} {count : Nat}
    (copy : PayloadWrite s t observed dst src count) : octets t.mem dst count = octets s.mem src count :=
  octets_of_cell_equal copy.write

theorem PayloadWrite.preserved {s t : CPU} {observed : Addr → Prop} {dst src : Addr} {count : Nat}
    (copy : PayloadWrite s t observed dst src count) {address : Addr} {length : Nat}
    (within : ∀ i < length, observed (address + BitVec.ofNat 64 i))
    (separate : ∀ i < length, ∀ j < count, address + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j) :
    octets t.mem address length = octets s.mem address length :=
  octets_of_cell_equal (fun i fit => copy.frame _ (within i fit) (separate i fit))

theorem CopyEdge.payload_write (copy : CopyEdge) {linked : LinkLayout} {base : Addr}
    {layout : TranslatedMemory} {placement : Placement} {m : RegisterMachine} {s t : CPU} {backing : Addr}
    (view : VirtualState layout m (copy.edge.entryState linked base (copy.edge.prepare s)))
    (mapping : ∀ a, placement.physical a = layout.backing a)
    (store : layout.StoreSpan ((copy.edge.argumentValues s).1) backing copy.size)
    (write : ∀ i < copy.size, t.mem.read8 ((copy.edge.argumentValues s).1 + BitVec.ofNat 64 i) =
      s.mem.read8 ((copy.edge.argumentValues s).2.1 + BitVec.ofNat 64 i))
    (frame : ∀ a, ¬outputBacking placement m (layout.backing a).toNat → t.mem.read8 a = s.mem.read8 a) :
    PayloadWrite s t layout.observed (copy.edge.argumentValues s).1 (copy.edge.argumentValues s).2.1 copy.size := by
  obtain ⟨dst, _source, count, _link⟩ := copy.entered_arguments view
  have span : layout.StoreSpan (pointer m) backing (output m).size := by
    rw [dst, count]
    exact store
  refine ⟨write, fun a seen apart => frame a (copy_outside_backing mapping span seen ?_)⟩
  simpa only [dst, count] using apart

private theorem payload_separation (base : Addr) (start count next length : Nat)
    (disjoint : start + count ≤ next ∨ next + length ≤ start)
    (fit : start + count ≤ 155 ∧ next + length ≤ 155) :
    ∀ i < count, ∀ j < length,
      base + BitVec.ofNat 64 start + BitVec.ofNat 64 i ≠
        base + BitVec.ofNat 64 next + BitVec.ofNat 64 j := by
  intro i hi j hj equal
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at equal
  have sums := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp equal)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at sums
  omega

theorem payload_at_copy_return {s domain challenge ephemeral destination : CPU} {observed : Addr → Prop}
    (payloadObserved : ∀ i < 155, observed (frameSP s + 112 + BitVec.ofNat 64 i))
    (domainCopy : PayloadWrite (entryState s) domain observed (frameSP s + 112) (s.pc - 512) 27)
    (challengeCopy : PayloadWrite domain challenge observed (frameSP s + 112 + 27) (s.reg 11) 63)
    (ephemeralCopy : PayloadWrite challenge ephemeral observed (frameSP s + 112 + 90) (s.reg 12 + 160) 33)
    (destinationCopy : PayloadWrite ephemeral destination observed (frameSP s + 112 + 123) (s.reg 13) 32) :
    let base := frameSP s + 112
    octets destination.mem base 27 = octets (entryState s).mem (s.pc - 512) 27 ∧
    octets destination.mem (base + 27) 63 = octets domain.mem (s.reg 11) 63 ∧
    octets destination.mem (base + 90) 33 = octets challenge.mem (s.reg 12 + 160) 33 ∧
    octets destination.mem (base + 123) 32 = octets ephemeral.mem (s.reg 13) 32 := by
  let base := frameSP s + 112
  have seen (start count : Nat) (fit : start + count ≤ 155) :
      ∀ i < count, observed (base + BitVec.ofNat 64 start + BitVec.ofNat 64 i) := by
    intro i inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact payloadObserved (start + i) (by omega)
  have fromDomain : ∀ i < 27, observed (base + BitVec.ofNat 64 i) := by
    intro i within
    exact payloadObserved i (by omega)
  constructor
  · have throughChallenge := challengeCopy.preserved fromDomain
      (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        payload_separation base 0 27 27 63 (by decide) (by decide))
    have throughEphemeral := ephemeralCopy.preserved fromDomain
      (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        payload_separation base 0 27 90 33 (by decide) (by decide))
    have throughDestination := destinationCopy.preserved fromDomain
      (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        payload_separation base 0 27 123 32 (by decide) (by decide))
    exact throughDestination.trans (throughEphemeral.trans (throughChallenge.trans domainCopy.copied))
  constructor
  · have throughEphemeral := ephemeralCopy.preserved (seen 27 63 (by decide))
      (payload_separation base 27 63 90 33 (by decide) (by decide))
    have throughDestination := destinationCopy.preserved (seen 27 63 (by decide))
      (payload_separation base 27 63 123 32 (by decide) (by decide))
    exact throughDestination.trans (throughEphemeral.trans challengeCopy.copied)
  constructor
  · exact (destinationCopy.preserved (seen 90 33 (by decide))
      (payload_separation base 90 33 123 32 (by decide) (by decide))).trans ephemeralCopy.copied
  · exact destinationCopy.copied

end Discv5.IDVerify.RISCV64
