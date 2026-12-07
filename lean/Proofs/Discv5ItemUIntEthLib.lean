import Reference.Discv5ItemUIntEthLib

namespace Discv5.ItemUInt

open EthLib.Serialization

private theorem decoded_eq (item : Item) (consistent : item.payload.length = item.length.toNat) :
    ethlibReference (some item) = reference (some item) := by
  by_cases reject : item.kind ≠ 1#64 ∨ 8 < item.length.toNat
  · simp [ethlibReference, reference, reject]
  · let data : ByteArray := ⟨(item.payload.map UInt8.ofBitVec).toArray⟩
    change (if _ then none else ((Rlp.Item.bytes data).toScalar.toOption.bind
      (fun value => some (BitVec.ofNat 64 value)))) =
      (if _ then none else if item.length = 0#64 then some 0#64
       else item.payload.head?.bind (fun first => if first = 0#8 then none else
         some (BitVec.ofNat 64 (Discv5.LoadBE.reference (item.payload.map UInt8.ofBitVec)))))
    rw [if_neg reject, if_neg reject]
    cases bytes : item.payload with
    | nil =>
      have zero : item.length = 0 := by
        apply BitVec.eq_of_toNat_eq
        rw [bytes] at consistent
        exact consistent.symm
      rw [zero]
      unfold data
      rw [bytes]
      rfl
    | cons first rest =>
      have nonempty : item.length ≠ 0#64 := by
        intro zero
        rw [bytes, zero] at consistent
        contradiction
      simp only [data, bytes, Rlp.Item.toScalar, List.map_cons,
        List.head?_cons, Option.some.injEq, Option.bind_some]
      rw [if_neg nonempty]
      by_cases leading : first = 0#8
      · subst first
        rfl
      · have distinct : UInt8.ofBitVec first ≠ 0 := fun equal =>
          leading (congrArg UInt8.toBitVec equal)
        rw [if_neg distinct, if_neg leading]
        rfl

theorem ethlibReference_eq (item : Option Item)
    (consistent : ∀ described, item = some described → described.payload.length = described.length.toNat) :
    ethlibReference item = reference item := by
  cases item with
  | none => rfl
  | some described => exact decoded_eq described (consistent _ rfl)

end Discv5.ItemUInt
