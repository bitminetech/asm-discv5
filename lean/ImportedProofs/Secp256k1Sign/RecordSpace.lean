import ImportedProofs.Secp256k1Sign.RecordResult

namespace Discv5.RecordBuild
open Discv5.Baseline (Address Region)
open Discv5.Copy.ARM64 (Within)

set_option maxHeartbeats 1000000

def window (base : Address) (start size : Nat) : Region := ⟨base + BitVec.ofNat 64 start,size⟩

theorem offset_nat {p : Address} {i : Nat} (fit : p.toNat + i < 2^64) :
    (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt fit]

theorem offset_in {p : Address} {size i : Nat} (valid : p.toNat + size ≤ 2^64) (fit : i < size) :
    (⟨p,size⟩ : Region).Contains (p + BitVec.ofNat 64 i) := by
  simp only [Region.Contains,offset_nat (by omega : p.toNat + i < 2^64)]
  omega

structure Space (state work : Address) : Prop where
  stateValid : state.toNat + 2096 ≤ 2^64
  workValid : work.toNat + 2112 ≤ 2^64
  disjoint : (⟨state,2096⟩ : Region).Disjoint ⟨work,2112⟩

variable {state work : Address} {x : Input} {i : Nat} {e : EntrySet.Entry}

theorem Space.away (space : Space state work) {a b : Nat} (ha : a < 2096) (hb : b < 2112) :
    state + BitVec.ofNat 64 a ≠ work + BitVec.ofNat 64 b := by
  intro equal
  apply space.disjoint _ (offset_in space.stateValid ha)
  rw [equal]
  exact offset_in space.workValid hb

theorem Space.kept (space : Space state work) (m : Arm64.Memory) (start : Nat) (bytes : Bytes)
    (room : start + bytes.length ≤ 2112) :
    StateKept m (m.writeBytes (work + BitVec.ofNat 64 start) bytes) state := by
  intro a ha
  apply Copy.ARM64.writeBytes_outside
  rintro ⟨j,hj,eq⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
  exact space.away ha (by omega : start + j < 2112) eq

structure Slice (whole sub : Region) : Prop where
  valid : sub.Valid
  contained : ∀ p, sub.Contains p → whole.Contains p

theorem window_slice {p : Address} {size start len : Nat}
    (valid : p.toNat + size ≤ 2^64) (before : start < size) (fit : start + len ≤ size) :
    Slice ⟨p,size⟩ (window p start len) := by
  have eq := offset_nat (by omega : p.toNat + start < 2^64)
  constructor
  · simp only [Region.Valid,window,eq];omega
  intro q inside
  simp only [Region.Contains,window,eq] at inside ⊢
  omega

theorem part_source (part : Part) :
    part.dataAddress (location state i) = state + BitVec.ofNat 64 (slot i + part.offset) := by
  rw [Part.dataAddress,location,BitVec.ofNat_add,BitVec.add_assoc]

theorem Space.field_regions (space : Space state work) (it : Iteration x i e) (part : Part) :
    let src := part.dataAddress (location state i)
    let dst := work + BitVec.ofNat 64 (part.prefix x i e).length
    let size := (part.contents e).length
    let written := (field (part.contents e)).length
    Slice ⟨state,2096⟩ ⟨src,size⟩ ∧ Slice ⟨work,2112⟩ ⟨dst,written⟩ ∧
      dst.toNat + written < 2^64 ∧ (⟨src,size⟩ : Region).Disjoint ⟨dst,written⟩ := by
  obtain ⟨_,output,input,_⟩ := it.part part
  have src := window_slice (start := slot i + part.offset) (len := (part.contents e).length)
    space.stateValid (by omega) (by omega)
  have dst := window_slice (start := (part.prefix x i e).length)
    (len := (field (part.contents e)).length) space.workValid (by omega) (by omega)
  have room := space.workValid
  rw [part_source]
  refine ⟨src,dst,?_,fun q h h' => space.disjoint _ (src.contained q h) (dst.contained q h')⟩
  rw [offset_nat (by omega : work.toNat + (part.prefix x i e).length < 2^64)]
  omega

end Discv5.RecordBuild
