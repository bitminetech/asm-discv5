import ImportedProofs.Secp256k1Sign.RecordChangeAction
import ImportedProofs.Secp256k1Sign.RecordChangeEmitRunsRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Baseline (Address)
open Discv5.EmitRecord.RISCV64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {p : Placement} {base : Address} {actual : Nat} {s u : Machine}

open Discv5.RISCV64.LinuxRAM (mappedBytes)

private theorem word_byte (p : Placement) (t : Machine) (a : Address) (j : Nat) (hj : j < 8) :
    window (view p t).byteAt a j = Action.littleByte (mappedBytes (view p t) a 8) j := by
  unfold window
  simp only [mappedBytes,BitVec.add_assoc,BitVec.reduceAdd]
  generalize b1 : (view p t).byteAt (a + 1#64) = v1
  generalize b2 : (view p t).byteAt (a + 2#64) = v2
  generalize b3 : (view p t).byteAt (a + 3#64) = v3
  generalize b4 : (view p t).byteAt (a + 4#64) = v4
  generalize b5 : (view p t).byteAt (a + 5#64) = v5
  generalize b6 : (view p t).byteAt (a + 6#64) = v6
  generalize b7 : (view p t).byteAt (a + 7#64) = v7
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Action.littleByte] <;> bv_decide

theorem Publication.Done.appended {t : Machine} {tr : Transcript}
    {a : Publication p base actual s} (h : a.Done t tr) :
    ∃ bs, Appended (view p t).byteAt (Action.RISCV64.buffer p s) (Action.RISCV64.used p s) bs ∧
      Outcome a.x a.req a.sk a.key a.before (window (view p t).byteAt (stateAddress p s))
        (Action.RISCV64.used p s) (some (action (Action.RISCV64.used p s) bs)) := by
  obtain ⟨_,_,bs,⟨count,header,size,bytes,pad⟩,outcome⟩ := h
  refine ⟨bs,?_,outcome⟩
  obtain ⟨cs,encoded,len,_⟩ := a.record_length
  rw [outcome.emitted a.val] at encoded
  have eq := Option.some.inj encoded
  subst cs
  have word : lengthWord p s = BitVec.ofNat 64 bs.size := by
    simp [← len,cachedLength]
  rw [word] at size
  unfold allocationSize at pad
  rw [len] at pad bytes
  apply RecordBuild.Change.appended (outputRegion p s).base rfl
  · intro j hj
    have byte := word_byte p t (countRegion p s).base j hj
    rw [count] at byte
    exact byte
  · exact header
  · intro j hj
    have byte := word_byte p t (publishedLengthAddress p s) j hj
    rw [size] at byte
    exact byte
  · intro j hj
    have eq := bytes j hj
    rw [List.getElem?_eq_getElem (by simpa using hj),List.getElem_map,Array.getElem_toList] at eq
    rw [window,BitVec.ofNat_add,← BitVec.add_assoc,getElem!_pos bs j hj]
    exact (Option.some.inj eq).symm
  · exact pad

end Discv5.RecordChange.RISCV64
