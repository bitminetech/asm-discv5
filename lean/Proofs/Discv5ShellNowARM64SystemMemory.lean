import Requirements.Discv5ShellNowARM64System
import Proofs.Discv5BucketARM64Prologue
import Proofs.Discv5ENREndpointARM64Memory

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Bucket.ARM64 (offset_in wordBytes savedBytes saved_length)
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same read64_same canRead_same)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm writeBytes_readable)
open Discv5.Zero.ARM64 (allPerm_split)

def Frame (s : State) (m : Memory) : Prop :=
  (∀ a, ¬Within (stack s) 64 a → m.cells a = s.mem.cells a) ∧ ∀ a, m.perm a = s.mem.perm a

theorem frame_refl (s : State) : Frame s s.mem :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem frame_saved (s : State) (n : Nat) (bound : n ≤ 4) :
    Frame s (s.mem.writeBytes (stack s) (savedBytes s n)) := by
  refine ⟨?_, fun a => writeBytes_perm _ _ a _⟩
  intro a apart
  apply writeBytes_outside
  rintro ⟨i, fit, eq⟩
  rw [saved_length] at fit
  exact apart ⟨i, by omega, eq⟩

theorem stack_aligned {target : Target} {api : Address} {s : State} (entry : Entry target api s) :
    (stack s).toNat % 16 = 0 := by
  unfold stack
  rw [BitVec.toNat_sub_of_le entry.lower]
  have h := entry.stackAligned
  have lower := entry.lower
  change (s.sp.toNat - 64) % 16 = 0
  omega

theorem stack_writable {target : Target} {api : Address} {s : State} {m : Memory}
    (entry : Entry target api s) (frame : Frame s m) (off width : Nat) (fit : off + width ≤ 64) :
    m.canWrite (stack s + BitVec.ofNat 64 off) width = true := by
  have grants := entry.stackWrite
  unfold Memory.canWrite at grants ⊢
  have preserve (base : Address) (n : Nat) : m.allPerm (fun p => p.w && !p.x) base n =
      s.mem.allPerm (fun p => p.w && !p.x) base n := by
    induction n generalizing base with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm, frame.2 base, ih]
  rw [preserve]
  rw [show 64 = off + (width + (64 - (off + width))) by omega, allPerm_split, allPerm_split] at grants
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp grants).2).1

theorem slot_same {target : Target} {api : Address} {s : State} {m : Memory}
    (entry : Entry target api s) (frame : Frame s m) :
    m.canRead (slot target s.pc) 8 = true ∧ m.read64 (slot target s.pc) = api := by
  have stable (i : Nat) (inside : i < 8) :
      m.cells (slot target s.pc + BitVec.ofNat 64 i) = s.mem.cells (slot target s.pc + BitVec.ofNat 64 i) := by
    apply frame.1
    intro insideStack
    exact (entry.stackApart _ insideStack).2.2 (offset_in entry.slotValid inside)
  exact ⟨(canRead_same _ _ stable).trans entry.readSlot, (read64_same _ stable).trans entry.address⟩

theorem image_length (target : Target) : (image target).length = 4 * (words target).length := by
  cases target <;> decide +kernel

private theorem loaded_frame {s : State} {m : Memory}
    {bytes : List (BitVec 32)} {base : Address} (frame : Frame s m)
    (valid : (Region.mk base (4 * bytes.length)).Valid)
    (separate : ∀ a, Within (stack s) 64 a → ¬ (Region.mk base (4 * bytes.length)).Contains a)
    (loaded : Loaded bytes base s.mem) :
    Loaded bytes base m := by
  intro site
  obtain ⟨aligned, exec, word⟩ := loaded site
  have stable (i : Nat) (inside : i < 4) :
      m.cells (sitePC base site.val + BitVec.ofNat 64 i) =
        s.mem.cells (sitePC base site.val + BitVec.ofNat 64 i) := by
    apply frame.1
    intro onStack
    apply separate _ onStack
    have bound : 4 * site.val + i < 4 * bytes.length := by have := site.isLt; omega
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in valid bound
  exact ⟨aligned, (allPerm_same _ _ _ stable).trans exec, (read32_same _ stable).trans word⟩

theorem main_loaded {target : Target} {api : Address} {s : State} {m : Memory}
    (entry : Entry target api s) (frame : Frame s m) : Loaded (words target) s.pc m := by
  have valid := entry.mainValid
  unfold mainRegion at valid
  rw [image_length] at valid
  apply loaded_frame frame valid _ entry.main
  intro a onStack
  have separate := (entry.stackApart _ onStack).1
  unfold mainRegion at separate
  rw [image_length] at separate
  exact separate

theorem thunk_loaded {target : Target} {api : Address} {s : State} {m : Memory}
    (entry : Entry target api s) (frame : Frame s m) :
    Loaded (importWords target) (importPC target s.pc) m := by
  have extent : 4 * (importWords target).length = 12 := by cases target <;> decide +kernel
  refine loaded_frame frame ?_ ?_ entry.imported
  · rw [extent]
    exact entry.importValid
  · intro a onStack
    rw [extent]
    exact (entry.stackApart _ onStack).2.1

end Discv5.ShellNow.ARM64.System
