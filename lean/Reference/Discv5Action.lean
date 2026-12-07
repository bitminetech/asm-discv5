import Std

namespace Discv5.Action

def bufferHeader : Nat := 24
def actionHeader : Nat := 16

structure Reservation where
  offset : Nat
  length : Nat
  usedAfter : Nat
  kind : BitVec 64

/-- Appending an action reserves its entire extent. The count measures bytes
after the buffer header, including the common header of every action. -/
def reference (capacity used length : Nat) (kind : BitVec 64) : Option Reservation :=
  if length ≤ capacity - bufferHeader - used then
    some ⟨bufferHeader + used, length, used + length, kind⟩
  else none

def littleByte (word : BitVec 64) (index : Nat) : BitVec 8 :=
  word.extractLsb' (8 * index) 8

/-- The record starts with size and kind as two little-endian words. Its
remaining bytes start at zero regardless of the previous workspace bytes. -/
def Reservation.byte (record : Reservation) (index : Nat) : BitVec 8 :=
  if index < 8 then littleByte (BitVec.ofNat 64 record.length) index
  else if index < actionHeader then littleByte record.kind (index - 8)
  else 0

theorem reference_short {capacity used length : Nat} {kind : BitVec 64}
    (short : capacity - bufferHeader - used < length) : reference capacity used length kind = none :=
  if_neg (Nat.not_le_of_gt short)

theorem reference_fits {capacity used length : Nat} {kind : BitVec 64}
    (enough : length ≤ capacity - bufferHeader - used) :
    reference capacity used length kind = some ⟨bufferHeader + used, length, used + length, kind⟩ :=
  if_pos enough

end Discv5.Action
