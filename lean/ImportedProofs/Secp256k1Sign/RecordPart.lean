import ImportedProofs.Secp256k1Sign.RecordTable

namespace Discv5.RecordBuild
open Discv5.Baseline (Address)
open Discv5.EntrySet (Entry)
open AES128GHASH.RV64 (octets)

inductive Part where
  | key | value
  deriving DecidableEq

def Part.edge : Part → Edge
  | .key => .key
  | .value => .value

def Part.offset : Part → Nat
  | .key => 8
  | .value => 24

def Part.metadata : Part → Nat
  | .key => 0
  | .value => 1

def Part.contents : Part → Entry → List UInt8
  | .key => Entry.key
  | .value => Entry.value

def Part.prefix (part : Part) (x : Input) (i : Nat) (e : Entry) :=
  match part with
  | .key => prefixBytes x i
  | .value => prefixBytes x i ++ field e.key

def Part.dataAddress (part : Part) (p : Address) := p + BitVec.ofNat 64 part.offset
def Part.sizeAddress (part : Part) (p : Address) := p + BitVec.ofNat 64 part.metadata

theorem TableSlot.part {m p e} (slot : TableSlot m p e) (part : Part) :
    (m.read8 (part.sizeAddress p)).toNat = (part.contents e).length ∧
    octets m (part.dataAddress p) (part.contents e).length = part.contents e := by
  cases part
  · exact ⟨by simpa [Part.sizeAddress,Part.metadata,Part.contents] using slot.keyLen,slot.key⟩
  · exact ⟨slot.valueLen,slot.value⟩

theorem Iteration.part {x i e} (it : Iteration x i e) (part : Part) :
    (part.contents e).length ≤ 64 ∧
      (part.prefix x i e).length + (field (part.contents e)).length ≤ 1353 ∧
      slot i + part.offset + (part.contents e).length ≤ 2040 ∧
      slot i + part.metadata < 2040 := by
  have key := it.keyLength.2
  have value := it.valueLength
  have endSlot : slot i + 96 ≤ 2040 := it.next.1 ▸ it.next.2
  have afterKey := it.afterKey
  have afterValue := it.afterValue
  cases part <;> simp only [Part.contents, Part.prefix, Part.offset, Part.metadata,List.length_append] <;> omega

theorem StateInput.part {m base x sk} (input : StateInput m base x sk)
    {i e} (it : Iteration x i e) (part : Part) :
    (m.read8 (part.sizeAddress (location base i))).toNat = (part.contents e).length ∧
    octets m (part.dataAddress (location base i)) (part.contents e).length = part.contents e := by
  obtain ⟨within,eq⟩ := List.getElem?_eq_some_iff.mp it.present
  subst e
  exact (input.entries _ within).part part

theorem octets_cons (m : Arm64.Memory) (p : Address) (n : Nat) :
    octets m p (n + 1) = UInt8.ofBitVec (m.read8 p) :: octets m (p + 1) n := by
  rw [octets,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [List.cons.injEq]
  constructor
  · simp
  · unfold octets
    apply List.map_congr_left
    intro i _
    have shift : p + BitVec.ofNat 64 (i + 1) = p + 1 + BitVec.ofNat 64 i := by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1 : Address)]
      rfl
    simp only [Function.comp_apply, shift]

end Discv5.RecordBuild
