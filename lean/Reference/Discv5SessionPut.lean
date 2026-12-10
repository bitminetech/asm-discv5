import Reference.Discv5SessionFind

/-! Local bounded cache adapter. EthLib's pinned Discv5.Session is stateless:
its ordinary-message reader takes an external `keyOf`. Slot placement, endpoint
identity, marker encoding, eviction, and the memory layout are local policy. -/
namespace Discv5.SessionPut

open Discv5.SessionFind

/-- The first free slot takes precedence over eviction. Otherwise retain the
lowest index with the least unsigned marker. The loop invariant is that `oldest`
is the first minimum among slots already visited. -/
def chooseFreeOrOldest (slots : Nat → Slot) : Nat → Nat → Nat → Nat
  | 0, _, oldest => oldest
  | remaining + 1, index, oldest =>
      if (slots index).marker == 0 then index
      else
        let next := if (slots index).marker.toNat < (slots oldest).marker.toNat
          then index else oldest
        chooseFreeOrOldest slots remaining (index + 1) next

def selected (slots : Nat → Slot) (identifier endpoint : Nat → BitVec 8) : Nat :=
  match reference slots identifier endpoint with
  | some index => index
  | none => chooseFreeOrOldest slots slotCount 0 0

structure Payload where
  identifier : Nat → BitVec 8
  endpoint : Nat → BitVec 8
  writeKey : Nat → BitVec 8
  readKey : Nat → BitVec 8
  counter : BitVec 64
  marker : BitVec 64

/-- The pre-fix machine code wraps the encoded marker at the maximum clock
value. This records the earlier behavior for the regression. -/
def encodedMarker (now : BitVec 64) : BitVec 64 := now + 1

/-- Monotonic marker, preserving the original encoding below max. -/
def saturatedMarker (now : BitVec 64) : BitVec 64 :=
  if now == 0xffffffffffffffff#64 then now else now + 1

def inserted (identifier endpoint writeKey readKey : Nat → BitVec 8)
    (now : BitVec 64) : Payload :=
  ⟨identifier, endpoint, writeKey, readKey, 0, saturatedMarker now⟩

/-- The bytes written to one 112-byte slot, in the local little-endian layout. -/
def scalarByte (value : BitVec 64) (offset : Nat) : BitVec 8 :=
  (value >>> (8 * offset)).truncate 8

def payloadByte (value : Payload) (offset : Nat) : BitVec 8 :=
  if offset < 32 then value.identifier offset
  else if offset < 64 then value.endpoint (offset - 32)
  else if offset < 72 then scalarByte value.marker (offset - 64)
  else if offset < 88 then value.writeKey (offset - 72)
  else if offset < 104 then value.readKey (offset - 88)
  else scalarByte value.counter (offset - 104)

/-- The frame is expressed over mathematical addresses. The machine adapter
must establish a non-wrapping slot extent before applying it. -/
def commit (before : Nat → BitVec 8) (slotBase : Nat) (value : Payload)
    (address : Nat) : BitVec 8 :=
  if slotBase ≤ address ∧ address < slotBase + slotSize then
    payloadByte value (address - slotBase)
  else before address

theorem selection_independent_of_keys (slots : Nat → Slot)
    (identifier endpoint writeKey readKey writeKey' readKey' : Nat → BitVec 8)
    (now : BitVec 64) :
    (selected slots identifier endpoint,
      (inserted identifier endpoint writeKey readKey now).marker) =
    (selected slots identifier endpoint,
      (inserted identifier endpoint writeKey' readKey' now).marker) := rfl

theorem saturation_before_max :
    saturatedMarker (0xfffffffffffffffe#64) = 0xffffffffffffffff#64 := by decide

theorem saturation_at_max :
    saturatedMarker (0xffffffffffffffff#64) = 0xffffffffffffffff#64 := by decide

theorem maximum_clock_wraps : encodedMarker (0xffffffffffffffff#64) = 0#64 := by decide

end Discv5.SessionPut
