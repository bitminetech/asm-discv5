import ImportedProofs.Discv5ENRDecode.ScalarPin
import ImportedProofs.Discv5ENRDecode.Reference

namespace Discv5.ENRDecode

open EthLib.Base
open EthLib.Networking.Enr
open EthLib.Serialization.Rlp

def optionalAddressItem (size : Nat) (value : Item) : Option (Vector UInt8 size) :=
  (Codec.ofItem value).toOption

def optionalPortItem (value : Item) : Option UInt16 :=
  (Codec.ofItem value).toOption

theorem optionalAddress_lookup (record : Enr) (key : ByteArray) (size : Nat) :
    optionalField (readAddress record key size) =
      (record.get key).bind (optionalAddressItem size) := by
  cases lookup : record.get key with
  | none => simp [readAddress, lookup, optionalField, pure, Except.pure]
  | some value =>
    cases decoded : (Codec.ofItem value : Except RlpError (Vector UInt8 size)) <;>
      simp [readAddress, lookup, optionalField, optionalAddressItem, decoded, Except.mapError, Except.toOption,
        Functor.map, Except.map]

theorem optionalPort_lookup (record : Enr) (key : ByteArray) :
    optionalField (readPort record key) = (record.get key).bind optionalPortItem := by
  cases lookup : record.get key with
  | none => simp [readPort, lookup, optionalField, pure, Except.pure]
  | some value =>
    cases decoded : (Codec.ofItem value : Except RlpError UInt16) <;>
      simp [readPort, lookup, optionalField, optionalPortItem, decoded, Except.mapError, Except.toOption,
        Functor.map, Except.map]

theorem optionalAddress_bytes (data : ByteArray) (size : Nat) :
    optionalAddressItem size (.bytes data) = if h : data.size = size then some ⟨data.data, h⟩ else none := by
  unfold optionalAddressItem
  change (do
    let bytes ← (Item.bytes data).toBytes
    if h : bytes.size = size then .ok (⟨bytes.data, h⟩ : Vector UInt8 size)
    else .error (.wrongLength size bytes.size) : Except RlpError (Vector UInt8 size)).toOption = _
  simp only [Item.toBytes, bind, Except.bind]
  split <;> rfl

private theorem ofBE_portWidth {bytes : List UInt8} (canonical : bytes.head? ≠ some 0) :
    ByteOrder.ofBE bytes < 2 ^ 16 ↔ bytes.length ≤ 2 := by
  constructor
  · intro fit
    cases bytes with
    | nil => simp
    | cons b rest =>
      have nonzero : b ≠ 0 := by simpa using canonical
      have pos : 1 ≤ b.toNat := by
        have nz : b.toNat ≠ 0 := fun h => nonzero (UInt8.toNat_inj.mp h)
        omega
      have numerator : ByteOrder.ofBE (b :: rest) =
          256 ^ rest.length * b.toNat + ByteOrder.ofBE rest := by
        rw [ByteOrder.ofBE_eq_foldl, List.foldl_cons, ByteOrder.foldl_ofBE]
        simp
      by_cases legal : (b :: rest).length ≤ 2
      · exact legal
      · have power := Nat.pow_le_pow_right (n := 256) (by decide) (show 2 ≤ rest.length by
          simp only [List.length_cons] at legal
          omega)
        have lower := Nat.mul_le_mul_left (256 ^ rest.length) pos
        rw [Nat.mul_one] at lower
        rw [numerator] at fit
        omega
  · intro width
    exact Nat.lt_of_lt_of_le (ByteOrder.ofBE_lt bytes)
      ((Nat.pow_le_pow_right (n := 256) (by decide) width).trans_eq (by decide))

theorem optionalPort_bytes (data : ByteArray) :
    optionalPortItem (.bytes data) =
      if data.size ≤ 2 ∧ data.data.toList.head? ≠ some 0 then
        some (UInt16.ofNat (Discv5.LoadBE.reference data.data.toList)) else none := by
  unfold optionalPortItem
  change (do return UInt16.ofNat (← (Item.bytes data).toScalarBelow 16) :
    Except RlpError UInt16).toOption = _
  by_cases canonical : data.data.toList.head? ≠ some 0
  · have width := ofBE_portWidth canonical
    change ByteOrder.ofBE data.data.toList < 2 ^ 16 ↔ data.size ≤ 2 at width
    by_cases fits : data.size ≤ 2
    · have number : ByteOrder.ofBE data.data.toList < 65536 := width.mpr fits
      simp [Item.toScalarBelow, scalar_bytes, canonical, bind, Except.bind,
        load_eq_ofBE, number, fits, pure, Except.pure, Except.toOption]
    · have number : ¬ ByteOrder.ofBE data.data.toList < 65536 := fun h => fits (width.mp h)
      simp [Item.toScalarBelow, scalar_bytes, canonical, bind, Except.bind,
        number, fits, Except.toOption]
  · have leading : data.data.toList.head? = some 0 := by simpa using canonical
    simp [Item.toScalarBelow, scalar_bytes, leading, bind, Except.bind, Except.toOption]

theorem checkV4Using_optional {decompress verify record checked}
    (accepted : checkV4Using decompress verify record = some checked) :
    checked.ipv4 = optionalField (readAddress record KEY_IP 4) ∧
      checked.udp4 = optionalField (readPort record KEY_UDP) ∧
      checked.ipv6 = optionalField (readAddress record KEY_IP6 16) ∧
      checked.udp6 = optionalField (readPort record KEY_UDP6) := by
  unfold checkV4Using at accepted
  split at accepted
  · contradiction
  · split at accepted
    · contradiction
    · cases keyAt : record.get keySecp256k1 with
      | none => simp [keyAt] at accepted
      | some item =>
        cases item with
        | list => simp [keyAt] at accepted
        | bytes key =>
          simp only [keyAt, bind, Option.bind] at accepted
          split at accepted
          · contradiction
          · cases pointAt : decompress key.data.toList with
            | none => simp [pointAt] at accepted
            | some point =>
              cases wireAt : encode record.content with
              | error _ => simp [pointAt, wireAt, Except.toOption] at accepted
              | ok wire =>
                simp only [pointAt, wireAt, Except.toOption] at accepted
                split at accepted
                · contradiction
                · cases accepted
                  exact ⟨rfl, rfl, rfl, rfl⟩

theorem reference_checked_optional {capacity wire checked}
    (success : reference capacity wire = .checked checked) :
    checked.ipv4 = optionalField (readAddress checked.record KEY_IP 4) ∧
      checked.udp4 = optionalField (readPort checked.record KEY_UDP) ∧
      checked.ipv6 = optionalField (readAddress checked.record KEY_IP6 16) ∧
      checked.udp6 = optionalField (readPort checked.record KEY_UDP6) := by
  unfold reference referenceUsing at success
  split at success
  · contradiction
  · cases decoded : EthLib.Networking.Enr.decode wire with
    | error error => simp only [decoded, Except.toOption, Option.bind] at success; contradiction
    | ok record =>
      simp only [decoded, Except.toOption, Option.bind] at success
      cases built : checkV4 record with
      | none => rw [built] at success; contradiction
      | some result =>
        rw [built] at success
        cases success
        exact (checkV4Using_checked built).1.symm ▸ checkV4Using_optional built

end Discv5.ENRDecode
