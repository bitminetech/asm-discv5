import ImportedProofs.Secp256k1Sign.RecordSpace
import Proofs.ARM64.ImportedCellFrame

namespace Discv5.RecordBuild
open Discv5.Baseline (Address Region)
open Arm64 (Memory)
open Crypto.ARM64.Imported (canRead_write8)
open Discv5.Copy.ARM64 (Within writeBytes_outside writeBytes_perm)

set_option maxHeartbeats 1800000

/-- A local update preserves the permission map and readable spans. Cells outside
    the write footprint, including their lazy-free metadata, are unchanged. -/
structure Update (scope : Address → Prop) (m n : Memory) : Prop where
  outside : ∀ q, ¬scope q → n.cells q = m.cells q
  perm : ∀ q, n.perm q = m.perm q
  readable : ∀ a size, m.canRead a size = true → n.canRead a size = true

variable {scope larger : Address → Prop} {m n t : Memory} {work : Address}

theorem Update.refl (scope : Address → Prop) (m : Memory) : Update scope m m :=
  ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ h => h⟩

theorem Update.trans (h : Update scope m n) (k : Update scope n t) : Update scope m t :=
  ⟨fun p hp => (k.outside p hp).trans (h.outside p hp),fun p => (k.perm p).trans (h.perm p),
    fun a size ok => k.readable a size (h.readable a size ok)⟩

theorem Update.extend (h : Update scope m n) (sub : ∀ q, scope q → larger q) : Update larger m n :=
  ⟨fun q away => h.outside q (fun hit => away (sub q hit)),h.perm,h.readable⟩

theorem Update.bytes (m : Memory) (p : Address) (bs : Bytes) :
    Update (Within p bs.length) m (m.writeBytes p bs) := by
  refine ⟨fun q off => writeBytes_outside _ _ _ _ off,fun q => writeBytes_perm _ _ _ _,?_⟩
  intro a size
  induction bs generalizing m p with
  | nil => exact fun h => h
  | cons b bs ih => exact fun h => ih _ _ (canRead_write8 m p b a size h)

theorem Update.writes (h : Update scope m n) (a : Address) (size : Nat) :
    n.canWrite a size = m.canWrite a size := by
  unfold Arm64.Memory.canWrite
  induction size generalizing a with
  | zero => rfl
  | succ size ih => simp only [Arm64.Memory.allPerm,h.perm,ih]

theorem Update.exec (h : Update scope m n) (a : Address) (size : Nat) :
    n.canExec a size = m.canExec a size := by
  unfold Arm64.Memory.canExec
  induction size generalizing a with
  | zero => rfl
  | succ size ih => simp only [Arm64.Memory.allPerm,h.perm,ih]

def workspace (work : Address) (link : Bool) (q : Address) : Prop :=
  Within work 2112 q ∨ (link = true ∧ Within (work - 8) 8 q)

abbrev LocalWrite (work : Address) (link : Bool) := Update (workspace work link)

theorem local_write (m : Memory) (work : Address) (link : Bool) (off : Nat) (bs : Bytes)
    (limit : off + bs.length ≤ 2112) :
    LocalWrite work link m (m.writeBytes (work + BitVec.ofNat 64 off) bs) := by
  apply (Update.bytes _ _ _).extend
  rintro q ⟨j,hj,eq⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
  exact .inl ⟨off+j,by omega,eq⟩

theorem local_outside {link : Bool} (h : LocalWrite work link m n) (q : Address)
    (off : ∀ i < 2112, q ≠ work + BitVec.ofNat 64 i)
    (slot : link = true → ∀ i < 8, q ≠ work - 8 + BitVec.ofNat 64 i) : n.cells q = m.cells q := by
  apply h.outside
  rintro (⟨i,hi,eq⟩ | ⟨yes,i,hi,eq⟩)
  · exact off i hi eq
  · exact slot yes i hi eq

end Discv5.RecordBuild
