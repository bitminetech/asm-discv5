import Proofs.Discv5ShellSockaddrARM64Fetch
import Std.Tactic.BVDecide

namespace Discv5.ShellSockaddr.ARM64

open Arm64 Discv5.Baseline
open Discv5.ENREndpoint.ARM64 (canRead_slice canRead_same canWrite_frame)
open Discv5.Zero.ARM64 (allPerm_split)
open Discv5.Copy.ARM64 (writeBytes_append)

theorem slice {p : Address} {n off width : Nat} (fit : off + width ≤ n) :
    Span p n (p + BitVec.ofNat 64 off) width := by
  intro i hi
  exact ⟨off + i, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem read_slice {profile : Profile} {s : State} {m : Memory}
    (entry : Entry profile s) (frame : Frame (output s) s.mem m)
    (off width : Nat) (fit : off + width ≤ 32) :
    m.canRead (input s + BitVec.ofNat 64 off) width = true ∧
      SameCells m s.mem (input s + BitVec.ofNat 64 off) width := by
  have stable : SameCells m s.mem (input s + BitVec.ofNat 64 off) width :=
    fun i hi => frame.1 _ (entry.inputApart _ (slice fit i hi))
  exact ⟨(canRead_same _ _ stable).trans (canRead_slice _ _ off width 32 fit entry.inputRead), stable⟩

theorem write_slice {profile : Profile} {s : State} {m : Memory}
    (entry : Entry profile s) (frame : Frame (output s) s.mem m)
    (off width : Nat) (fit : off + width ≤ 32) :
    m.canWrite (output s + BitVec.ofNat 64 off) width = true := by
  rw [canWrite_frame frame]
  have h := entry.outputWrite
  unfold Memory.canWrite at h ⊢
  rw [show 32 = off + (width + (32 - (off + width))) by omega, allPerm_split, allPerm_split] at h
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1

def sizedBytes (width : MemWidth) (value : Address) : List (BitVec 8) :=
  (List.range width.bytes).map fun i => value.extractLsb' (8*i) 8

theorem sizedBytes_length (width : MemWidth) (v : Address) : (sizedBytes width v).length = width.bytes := by
  simp [sizedBytes]

theorem writeSized_bytes (m : Memory) (p : Address) (width : MemWidth) (v : Address) :
    m.writeSized width p v = m.writeBytes p (sizedBytes width v) := by
  have low16 (i : Fin 2) :
      (v.truncate 16).extractLsb' (8*i.val) 8 = v.extractLsb' (8*i.val) 8 := by
    have hi : i.val = 0 ∨ i.val = 1 := by have h := i.isLt; omega
    rcases hi with h | h <;> rw [h] <;> exact BitVec.extractLsb'_setWidth_of_le (by decide)
  have low32 (i : Fin 4) :
      (v.truncate 32).extractLsb' (8*i.val) 8 = v.extractLsb' (8*i.val) 8 := by
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have h := i.isLt; omega
    rcases hi with h | h | h | h <;> rw [h] <;> exact BitVec.extractLsb'_setWidth_of_le (by decide)
  cases width
  · rfl
  · change (m.write8 (p + 0#64) ((v.truncate 16).extractLsb' 0 8)).write8
      (p + 1#64) ((v.truncate 16).extractLsb' 8 8) =
        (m.write8 p (v.extractLsb' 0 8)).write8 (p + 1#64) (v.extractLsb' 8 8)
    have first : (v.truncate 16).extractLsb' 0 8 = v.extractLsb' 0 8 := low16 0
    have second : (v.truncate 16).extractLsb' 8 8 = v.extractLsb' 8 8 := low16 1
    rw [BitVec.add_zero, first, second]
  · rw [Memory.writeSized, Discv5.ENREndpoint.ARM64.write32_bytes]
    unfold Discv5.ENREndpoint.ARM64.word32Bytes
    have first : (v.truncate 32).extractLsb' 0 8 = v.extractLsb' 0 8 := low32 0
    have second : (v.truncate 32).extractLsb' 8 8 = v.extractLsb' 8 8 := low32 1
    have third : (v.truncate 32).extractLsb' 16 8 = v.extractLsb' 16 8 := low32 2
    have fourth : (v.truncate 32).extractLsb' 24 8 = v.extractLsb' 24 8 := low32 3
    rw [first, second, third, fourth]
    rfl
  · rw [Memory.writeSized, Discv5.Bucket.ARM64.write64_bytes]
    rfl

theorem store_frame {base : Address} (m : Memory) (off : Nat) (width : MemWidth) (value : Address)
    (fit : off + width.bytes ≤ 32) :
    Frame base m (m.writeSized width (base + BitVec.ofNat 64 off) value) := by
  rw [writeSized_bytes]
  exact Discv5.ENREndpoint.ARM64.Frame.write _ _ _ (by rwa [sizedBytes_length])

theorem pair_frame {base : Address} (m : Memory) (off : Nat) (v w : Address) (fit : off + 16 ≤ 32) :
    Frame base m ((m.write64 (base + BitVec.ofNat 64 off) v).write64
      (base + BitVec.ofNat 64 (off+8)) w) := by
  exact Discv5.ENREndpoint.ARM64.Frame.trans
    (Discv5.ENREndpoint.ARM64.Frame.write64 m off v (by omega))
    (Discv5.ENREndpoint.ARM64.Frame.write64 _ _ w (by omega))

end Discv5.ShellSockaddr.ARM64
