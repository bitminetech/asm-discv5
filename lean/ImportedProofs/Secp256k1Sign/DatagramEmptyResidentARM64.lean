import ImportedProofs.Secp256k1Sign.RecordChangeAcrossARM64
import ImportedProofs.Secp256k1Sign.DatagramEmptyMemoryARM64

namespace Discv5.OnDatagram.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (CtrRoutine literalProgram)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Copy.ARM64 (Entry Completed)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_perm writeWords_outside)
open Crypto.Baseline (Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5400000

open Discv5.Copy.ARM64 (Within)

structure Resident (m : Memory) : Prop where
  read : ∀ p n, m.canRead p n = true
  perm : ∀ q, m.perm q = ram.perm q
  code : ∀ q, 1048576 ≤ q.toNat → m.cells q = ram.cells q

variable {m : Memory} {t u : State} {xs : List Copy.ARM64.Observation}

theorem Resident.loaded (h : Resident m) (k : Slot) : k.program.CodeLoaded m := by
  obtain ⟨align,fit,bytes⟩ := codeLoaded_iff.mp k.loaded
  refine codeLoaded_iff.mpr ⟨align,fit,?_⟩
  intro j hj
  have high : 1048576 ≤ (k.program.base + BitVec.ofNat 64 j).toNat := by
    have small := Nat.mod_le j (2^64)
    have pos := k.layout
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
    omega
  simpa only [Memory.read8,Memory.perm,Memory.isLazyFree,h.code _ high] using bytes j hj

theorem ram_read (p : Address) (n : Nat) : ram.canRead p n = true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.canRead,Memory.allPerm,Memory.allNoLazyFree] at *
    simp [Memory.perm,Memory.isLazyFree,ram,Perm.rwx,Perm.rx,Perm.rw] at *
    split <;> simp_all

theorem Resident.write (h : Resident m) {p : Address} {n : Nat} (low : p.toNat + n ≤ 1048576) :
    m.canWrite p n = true := by
  apply (allPerm_true_iff _ (fun p => p.w && !p.x) _ _).mpr
  intro j hj
  rw [h.perm]
  have lo : (p + BitVec.ofNat 64 j).toNat < 1048576 := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [Memory.perm,ram,if_pos lo]
  rfl

theorem Resident.exec (h : Resident m) {p : Address} (lo : 1048576 ≤ p.toNat)
    (hi : p.toNat ≤ 3145728) : m.canExec p 4 = true := by
  apply (allPerm_true_iff _ (·.x) _ _).mpr
  intro j hj
  rw [h.perm]
  have pos : ¬(p + BitVec.ofNat 64 j).toNat < 1048576 := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)]
    omega
  simp only [Memory.perm,ram,if_neg pos]
  rfl

theorem not_in_data {dst q : Address} {n : Nat}
    (low : dst.toNat+n ≤ 1048576) (hi : 1048576 ≤ q.toNat) : ¬Within dst n q := by
  rintro ⟨j,hj,rfl⟩
  rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hi
  omega

theorem Resident.store (h : Resident m) {p : Address} (lo : p.toNat+8 ≤ 1048576) (v : Address) :
    Resident (m.write64 p v) := by
  refine ⟨fun x n => canRead_write64 _ _ _ _ _ (h.read x n),fun q => ?_,fun q high => ?_⟩
  · simp only [Memory.write64,perm_write8,h.perm]
  · exact (Bucket.ARM64.write64_outside _ _ _ _ (not_in_data lo high)).trans (h.code _ high)

theorem Resident.copy (h : Resident t.mem) {c} (a : MoveEntry c t)
    (run : Completed t u xs) (lo : c.dst.toNat+c.bytes ≤ 1048576) : Resident u.mem := by
  obtain ⟨_,_,_,_,_,_,perm⟩ := a.result run
  have frame := (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ a.ready run).2.1
  rw [a.dst,a.length] at frame
  exact ⟨fun x n => RecordChange.ARM64.copy_reads a.ready run _ _ (h.read x n),
    fun q => (perm q).trans (h.perm q),
    fun q high => (frame _ (not_in_data lo high)).trans (h.code _ high)⟩

end Discv5.OnDatagram.ARM64.Example
