import Proofs.Discv5ShellReceiveMacOSArm64PollRun

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity eventCapacity senderCapacity)
open Now (childState savedBase stackBase afterSaves)

/-- Only the given addresses may change. Even at those addresses, permissions are fixed. -/
structure Changes (allowed : Address → Prop) (m t : Memory) : Prop where
  cells : ∀ p, ¬allowed p → t.cells p = m.cells p
  readable : ∀ p n, m.canRead p n = true → t.canRead p n = true
  perms : ∀ test p n, t.allPerm test p n = m.allPerm test p n

namespace Changes
variable {allowed : Address → Prop} {m t u : Memory} {a : Address}

theorem refl (allowed : Address → Prop) (m : Memory) : Changes allowed m m :=
  ⟨fun _ _ => rfl, fun _ _ hr => hr, fun _ _ _ => rfl⟩

theorem trans (h : Changes allowed m t) (k : Changes allowed t u) : Changes allowed m u :=
  ⟨fun p hp => (k.cells p hp).trans (h.cells p hp),
   fun p n r => k.readable p n (h.readable p n r),
   fun test p n => (k.perms test p n).trans (h.perms test p n)⟩

theorem byte (h : Changes allowed m t) (b : BitVec 8) (ok : allowed a) :
    Changes allowed m (t.write8 a b) := by
  refine ⟨fun p hp => ?_,
    fun p n r => Discv5.Bucket.ARM64.write_bytes_preserves_read t a p [b] n (h.readable p n r),
    fun test p n => (patch_allPerm _ _ _ _ _ _).trans (h.perms test p n)⟩
  have ne : p ≠ a := fun eq => hp (eq.symm ▸ ok)
  simp only [Memory.write8, if_neg ne, h.cells p hp]

def Allows (allowed : Address → Prop) (p : Address) (n : Nat) :=
  ∀ i < n, allowed (p + BitVec.ofNat 64 i)

theorem Allows.part {p : Address} {n : Nat} (h : Allows allowed p n)
    (off width : Nat) (fit : off + width ≤ n) : Allows allowed (p + BitVec.ofNat 64 off) width := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem half (h : Changes allowed m t) (b : BitVec 16) (ok : Allows allowed a 2) :
    Changes allowed m (t.write16 a b) := by
  unfold Memory.write16
  apply Changes.byte
  · apply h.byte
    simpa using ok 0 (by decide)
  · exact ok 1 (by decide)

theorem word (h : Changes allowed m t) (b : BitVec 32) (ok : Allows allowed a 4) :
    Changes allowed m (t.write32 a b) := by
  unfold Memory.write32
  apply Changes.byte
  · apply Changes.byte
    · apply Changes.byte
      · apply h.byte
        simpa using ok 0 (by decide)
      · exact ok 1 (by decide)
    · exact ok 2 (by decide)
  · exact ok 3 (by decide)

theorem bytes (h : Changes allowed m t) (bs : List (BitVec 8)) (ok : Allows allowed a bs.length) :
    Changes allowed m (t.writeBytes a bs) := by
  induction bs generalizing t a with
  | nil => exact h
  | cons b bs ih =>
    have start : allowed a := by simpa using ok 0 (by simp)
    exact ih (h.byte b start) (ok.part 1 bs.length (by simp; omega))

theorem sparse {n : Nat} (h : Changes allowed m t) (bs : List (Fin n × UInt8))
    (ok : Allows allowed a n) : Changes allowed m (partialWrite t a bs) := by
  induction bs generalizing t with
  | nil => exact h
  | cons entry bs ih => exact ih (h.byte _ (ok entry.1.val entry.1.isLt))

theorem writable (h : Changes allowed m t) (a : Address) (n : Nat) :
    t.canWrite a n = m.canWrite a n := h.perms _ _ _

theorem executable (h : Changes allowed m t) (a : Address) (n : Nat) :
    t.canExec a n = m.canExec a n := h.perms _ _ _

end Changes

end Discv5.ShellReceive.MacOS.ARM64
