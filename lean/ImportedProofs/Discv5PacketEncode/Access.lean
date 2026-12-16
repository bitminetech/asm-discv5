import ImportedProofs.Discv5PacketEncode.Workspace
import ImportedProofs.Discv5PacketEncode.Loans

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region BorrowScope)
open Arm64 (Memory Perm)

/-- Read and write authority over the data regions at the parent boundary.
    The executable image has independent grants. -/
structure DataRights (l : Layout) (f : Frame) (read write : Address → Prop) : Prop where
  readable : ∀ p, (packetScope l f (fun _ => False)).protected p → read p
  writable : ∀ p, (packetScope l f (fun _ => False)).exclusive p → write p

/-- A subcall's logical permissions remove unborrowed addresses and writes to shared
bytes. No page protection operation takes place in the native execution. -/
noncomputable def viewPermission (scope : BorrowScope) (memory : Memory) (p : BitVec 64) : Option Perm := by
  classical
  exact if scope.protected p then
    some ⟨(memory.perm p).r, (memory.perm p).w && decide (scope.exclusive p),
      (memory.perm p).x, false, true⟩ else none

noncomputable def viewMemory (scope : BorrowScope) (memory : Memory) : Memory :=
  Memory.ofFn memory.read8 (viewPermission scope memory)

theorem viewMemory_perm (scope : BorrowScope) (memory : Memory) (p : BitVec 64) :
    (viewMemory scope memory).perm p = viewPermission scope memory p := by
  classical
  by_cases on : scope.protected p <;>
    simp [viewMemory, viewPermission, on, Memory.ofFn, Memory.perm, Perm.rwx]

variable {scope : BorrowScope} {m : Memory} {p : Address}

theorem view_permissions (scope : BorrowScope) (m : Memory) :
    (∀ a, ((viewMemory scope m).perm a).r = true → scope.protected a) ∧
    (∀ a, ((viewMemory scope m).perm a).x = true → scope.protected a) ∧
    (∀ a, (((viewMemory scope m).perm a).w && !((viewMemory scope m).perm a).x) = true →
      scope.exclusive a) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p read
    rw [viewMemory_perm] at read
    by_cases on : scope.protected p
    · exact on
    · simp [viewPermission, on] at read
  · intro p exec
    rw [viewMemory_perm] at exec
    by_cases on : scope.protected p
    · exact on
    · simp [viewPermission, on] at exec
  · intro p write
    rw [viewMemory_perm] at write
    by_cases off : scope.exclusive p
    · exact off
    · by_cases on : scope.protected p <;>
        simp [viewPermission, on, off] at write

theorem view_read (on : scope.protected p) (grant : m.canRead p 1 = true) :
    (viewMemory scope m).canRead p 1 = true := by
  classical
  have live : (viewMemory scope m).isLazyFree p = false := by
    simp [viewMemory, viewPermission, Memory.isLazyFree, Memory.ofFn, on]
  simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_true] at grant ⊢
  simpa [viewMemory_perm, viewPermission, on, live] using (Bool.and_eq_true_iff.mp grant).1

theorem view_write (on : scope.exclusive p) (grant : m.canWrite p 1 = true) :
    (viewMemory scope m).canWrite p 1 = true := by
  classical
  have held : scope.protected p := .inr on
  simp only [Memory.canWrite, Memory.allPerm, Bool.and_true] at grant ⊢
  simpa [viewMemory_perm, viewPermission, held, on] using grant

theorem view_live (on : scope.protected p) :
    (viewMemory scope m).isLazyFree p = false := by
  classical
  simp [viewMemory,viewPermission, Memory.isLazyFree, Memory.ofFn,on]

theorem view_refines (on : scope.protected p) :
    (viewMemory scope m).read8 p = m.read8 p ∧
    (((viewMemory scope m).perm p).r = true → (m.perm p).r = true) ∧
    (((viewMemory scope m).perm p).w = true → (m.perm p).w = true) ∧
    (((viewMemory scope m).perm p).x = true → (m.perm p).x = true) := by
  classical
  by_cases own : scope.exclusive p <;>
    simp [viewMemory_perm,viewPermission,on,own] <;> rfl

variable {l : Layout} {f : Frame} {i : Input} {a : Authdata}

theorem MaskData.narrow (data : MaskData m l f i a) (scope : BorrowScope) :
    MaskData (viewMemory scope m) l f i a :=
  ⟨fun j h => data.dest j h,fun j h => data.iv j h,
    ⟨data.input.size,data.input.offset,data.input.count,data.input.bytes⟩,data.capacity⟩

theorem SealData.narrow (data : SealData m l f i a) (scope : BorrowScope) :
    SealData (viewMemory scope m) l f i a :=
  ⟨fun j h => data.key j h,fun j h => data.iv j h,
    ⟨data.input.size,data.input.offset,data.input.count,data.input.bytes⟩,
    ⟨data.aad.size,data.aad.offset,data.aad.count,data.aad.bytes⟩,data.capacity⟩

end Discv5.PacketEncode
