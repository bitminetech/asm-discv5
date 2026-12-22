import Reference.Discv5StepCommit
import Proofs.Discv5BucketARM64Memory

namespace Discv5.Step

open Arm64 (Memory)
open Zero.ARM64 (Within)
open Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def clockMemory (m : Memory) (state scratch actions time : Word) :=
  (((m.write64 (state+152) time).write64 (scratch+24#64) time).write64
    (scratch+8#64) state).write64 (scratch+16#64) actions

def ClockSpace (state scratch : Word) :=
  ∀ j < 8, ¬Within scratch 32 (state+152+BitVec.ofNat 64 j)

structure ClockWords (m : Memory) (state scratch actions time : Word) : Prop where
  current : m.read64 (state+152) = time
  clock : m.read64 (scratch+24#64) = time
  node : m.read64 (scratch+8#64) = state
  queue : m.read64 (scratch+16#64) = actions

variable {state scratch actions time : Word}

private theorem outside (p : Word) (d : Nat) (small : d+8 ≤ 32) {q : Word}
    (h : ¬Within p 32 q) : ¬Within (p+BitVec.ofNat 64 d) 8 q := by
  rintro ⟨i,hi,rfl⟩
  apply h
  exact ⟨d+i,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem clock_outside (m : Memory) (q : Word) (old : ¬Within (state+152) 8 q)
    (off : ¬Within scratch 32 q) :
    (clockMemory m state scratch actions time).cells q = m.cells q := by
  rw [clockMemory,write64_outside _ _ _ _ (outside scratch 16 (by decide) off),
    write64_outside _ _ _ _ (outside scratch 8 (by decide) off),
    write64_outside _ _ _ _ (outside scratch 24 (by decide) off),write64_outside _ _ _ _ old]

private theorem apart (p : Word) (a b : Nat) (ha : a+8 ≤ 32) (hb : b+8 ≤ 32)
    (ne : a+8 ≤ b ∨ b+8 ≤ a) :
    ∀ i < 8, ¬Within (p+BitVec.ofNat 64 b) 8 (p+BitVec.ofNat 64 a+BitVec.ofNat 64 i) := by
  rintro i hi ⟨j,hj,e⟩
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at e
  have w : BitVec.ofNat 64 (a+i) = BitVec.ofNat 64 (b+j) := by bv_omega
  have eq := congrArg BitVec.toNat w
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a+i < 2^64 by omega),
    Nat.mod_eq_of_lt (show b+j < 2^64 by omega)] at eq
  omega

theorem clock_words (m : Memory) (state scratch actions time : Word)
    (h : ClockSpace state scratch) :
    ClockWords (clockMemory m state scratch actions time) state scratch actions time := by
  constructor
  · rw [clockMemory,read64_write64_disjoint _ _ _ _ (fun i hi => outside scratch 16 (by decide) (h i hi)),
      read64_write64_disjoint _ _ _ _ (fun i hi => outside scratch 8 (by decide) (h i hi)),
      read64_write64_disjoint _ _ _ _ (fun i hi => outside scratch 24 (by decide) (h i hi)),read64_write64]
  · rw [clockMemory,read64_write64_disjoint _ _ _ _ (apart scratch 24 16 (by decide) (by decide) (by decide)),
      read64_write64_disjoint _ _ _ _ (apart scratch 24 8 (by decide) (by decide) (by decide)),read64_write64]
  · rw [clockMemory,read64_write64_disjoint _ _ _ _ (apart scratch 8 16 (by decide) (by decide) (by decide)),
      read64_write64]
  · rw [clockMemory,read64_write64]

end Discv5.Step
