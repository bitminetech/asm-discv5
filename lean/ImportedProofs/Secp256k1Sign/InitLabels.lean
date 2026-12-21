import ImportedProofs.Secp256k1Sign.InitApplied
import ImportedProofs.Secp256k1Sign.RecordChangeEvent
import Models.Discv5Init

namespace Discv5.Init

open Arm64 (Memory)
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
open RecordBuild (stateAt)
open RecordBuild.Change (ReadByte Same field window)
open EntrySet (Entry)

set_option maxRecDepth 26000
set_option maxHeartbeats 2000000
attribute [local irreducible] Point.mul nodeId

def Pool (read : ReadByte) (p : Address) :=
  ∀ i (hi : i < labels.length), read (p + BitVec.ofNat 64 i) = labels[i].toBitVec

variable {read : ReadByte} {p root : Address} {c : Config} {d : Fn} {m : Memory} {xs : List Entry}

theorem Pool.slice (h : Pool read p) (off n : Nat) (fit : off+n ≤ labels.length) :
    field read (p + BitVec.ofNat 64 off) n = (labels.drop off).take n := by
  apply List.ext_getElem
  · simp only [field,List.length_map,List.length_range,List.length_take,List.length_drop]
    omega
  · intro i hi _
    have lt : i < n := by simpa only [field,List.length_map,List.length_range] using hi
    simp only [field,List.getElem_map,List.getElem_range,List.getElem_take,List.getElem_drop]
    rw [BitVec.add_assoc,← BitVec.ofNat_add,h _ (by omega)]

theorem Pool.id (h : Pool read p) :
    (⟨field read p 2,field read (p+2) 2⟩ : Entry) = idEntry := by
  have key := h.slice 0 2 (by decide)
  rw [show p + 0#64 = p from BitVec.add_zero p] at key
  exact congrArg₂ Entry.mk key (h.slice 2 2 (by decide))

theorem PartialTable.compressed (h : PartialTable m root c d xs) (ok : c.scalar = some d)
    (same : Same (window read root) (stateAt m root)) :
    field read (root+32) 33 = (publicEntry d).value := by
  let bytes := (Point.mul d Point.generator).encodeCompressed.data
  have size : bytes.size = 33 := (sizes ok).1
  change field read _ _ = bytes.toList
  apply List.ext_getElem
  · simp [field,size]
  intro i hi _
  have lt : i < 33 := by simpa only [field,List.length_map,List.length_range] using hi
  have old := (same (32 + i) (by omega)).trans (h.other _ (by omega) (by omega))
  rw [Node.fields,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left] at old
  change window read root (32 + i) = octet bytes i at old
  rw [window,BitVec.ofNat_add,← BitVec.add_assoc,octet,Array.getElem?_eq_getElem (by omega)] at old
  simp only [field,List.getElem_map,List.getElem_range,Array.getElem_toList]
  exact congrArg UInt8.ofBitVec old

theorem Pool.secp (h : Pool read p) (table : PartialTable m root c d xs)
    (ok : c.scalar = some d) (same : Same (window read root) (stateAt m root)) :
    (⟨field read (p+24) 9,field read (root+32) 33⟩ : Entry) = publicEntry d := by
  exact congrArg₂ Entry.mk (h.slice 24 9 (by decide)) (table.compressed ok same)

end Discv5.Init
