import Requirements.Discv5ShellNowARM64System
import Proofs.Discv5BucketARM64Prologue
import Proofs.Discv5ENREndpointARM64Memory
import Proofs.Discv5ENREndpointARM64Steps

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Bucket.ARM64 (offset_in wordBytes savedBytes saved_length)
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same read64_same canRead_same)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm writeBytes_readable)
open Discv5.Zero.ARM64 (allPerm_split)

def Frame (s : State) (m : Memory) (target : Target := .macos) : Prop :=
  (∀ a, ¬FrameByte target s a → m.cells a = s.mem.cells a) ∧ ∀ a, m.perm a = s.mem.perm a

theorem frame_refl {target : Target} (s : State) : Frame s s.mem target :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem frame_saved {target : Target} (s : State) (n : Nat) (bound : n ≤ 4) :
    Frame s (s.mem.writeBytes (stack s) (savedBytes s n)) target := by
  refine ⟨?_, fun a => writeBytes_perm _ _ a _⟩
  intro a apart
  apply writeBytes_outside
  rintro ⟨i, fit, eq⟩
  rw [saved_length] at fit
  have inside : Within (stack s) 64 a := ⟨i, by omega, eq⟩
  cases target
  · exact apart (Or.inl inside)
  · exact apart inside

theorem output_to_saved (s : State) : output s + 16#64 = stack s := BitVec.sub_add_cancel _ _

theorem stack_lower {target : Target} {api : Address} {s : State} (entry : Entry target api s) :
    64 ≤ s.sp.toNat := by
  cases target
  · have h : 80 ≤ s.sp.toNat := entry.lower
    omega
  · exact entry.lower

theorem saved_stack_read {target : Target} {api : Address} {s : State} (entry : Entry target api s) :
    s.mem.canRead (stack s) 64 = true := by
  cases target
  · have h := Discv5.ENREndpoint.ARM64.canRead_slice s.mem (output s) 16 64 80 (by decide) entry.stackRead
    rw [show output s + BitVec.ofNat 64 16 = stack s from output_to_saved s] at h
    exact h
  · exact entry.stackRead

private theorem write_slice (m : Memory) (base : Address) (off width extent : Nat)
    (fit : off + width ≤ extent) (grant : m.canWrite base extent = true) :
    m.canWrite (base + BitVec.ofNat 64 off) width = true := by
  unfold Memory.canWrite at grant ⊢
  rw [show extent = off + (width + (extent - (off + width))) by omega, allPerm_split, allPerm_split] at grant
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp grant).2).1

theorem saved_stack_write {target : Target} {api : Address} {s : State} (entry : Entry target api s) :
    s.mem.canWrite (stack s) 64 = true := by
  cases target
  · have h := write_slice s.mem (output s) 16 64 80 (by decide) entry.stackWrite
    rw [show output s + BitVec.ofNat 64 16 = stack s from output_to_saved s] at h
    exact h
  · exact entry.stackWrite

theorem output_permissions {api : Address} {s : State} (entry : Entry .windows api s) :
    s.mem.canRead (output s) 8 = true ∧ s.mem.canWrite (output s) 8 = true := by
  constructor
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      Discv5.ENREndpoint.ARM64.canRead_slice s.mem (output s) 0 8 80 (by decide) entry.stackRead
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      write_slice s.mem (output s) 0 8 80 (by decide) entry.stackWrite

theorem stack_aligned {target : Target} {api : Address} {s : State} (entry : Entry target api s) :
    (stack s).toNat % 16 = 0 := by
  unfold stack
  rw [BitVec.toNat_sub_of_le (stack_lower entry)]
  have h := entry.stackAligned
  have lower := stack_lower entry
  change (s.sp.toNat - 64) % 16 = 0
  omega

theorem stack_writable {target : Target} {api : Address} {s : State} {m : Memory}
    (entry : Entry target api s) (frame : Frame s m target) (off width : Nat) (fit : off + width ≤ 64) :
    m.canWrite (stack s + BitVec.ofNat 64 off) width = true := by
  have grants := saved_stack_write entry
  unfold Memory.canWrite at grants ⊢
  have preserve (base : Address) (n : Nat) : m.allPerm (fun p => p.w && !p.x) base n =
      s.mem.allPerm (fun p => p.w && !p.x) base n := by
    induction n generalizing base with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm, frame.2 base, ih]
  rw [preserve]
  rw [show 64 = off + (width + (64 - (off + width))) by omega, allPerm_split, allPerm_split] at grants
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp grants).2).1

theorem frameApart {target : Target} {api : Address} {s : State} (entry : Entry target api s) {a : Address}
    (inside : FrameByte target s a) :
    ¬ (mainRegion target s).Contains a ∧ ¬ (importRegion target s).Contains a ∧ ¬ (slotRegion target s).Contains a := by
  cases target
  · apply entry.stackApart
    rcases inside with ⟨i,fit,rfl⟩ | ⟨i,fit,rfl⟩
    · refine ⟨16+i, by change 16 + i < 80; omega, ?_⟩
      change stack s + BitVec.ofNat 64 i = output s + BitVec.ofNat 64 (16+i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, output_to_saved]
    · exact ⟨i, by change i < 80; omega, rfl⟩
  · exact entry.stackApart a inside

theorem slot_same {target : Target} {api : Address} {s : State} {m : Memory}
    (entry : Entry target api s) (frame : Frame s m target) :
    m.canRead (slot target s.pc) 8 = true ∧ m.read64 (slot target s.pc) = api := by
  have stable (i : Nat) (inside : i < 8) :
      m.cells (slot target s.pc + BitVec.ofNat 64 i) = s.mem.cells (slot target s.pc + BitVec.ofNat 64 i) := by
    apply frame.1
    intro insideStack
    exact (frameApart entry insideStack).2.2 (offset_in entry.slotValid inside)
  exact ⟨(canRead_same _ _ stable).trans entry.readSlot, (read64_same _ stable).trans entry.address⟩

theorem image_length (target : Target) : (image target).length = 4 * (words target).length := by
  cases target <;> decide +kernel

private theorem loaded_frame {target : Target} {s : State} {m : Memory}
    {bytes : List (BitVec 32)} {base : Address} (frame : Frame s m target)
    (valid : (Region.mk base (4 * bytes.length)).Valid)
    (separate : ∀ a, FrameByte target s a → ¬ (Region.mk base (4 * bytes.length)).Contains a)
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
    (entry : Entry target api s) (frame : Frame s m target) : Loaded (words target) s.pc m := by
  have valid := entry.mainValid
  unfold mainRegion at valid
  rw [image_length] at valid
  apply loaded_frame frame valid _ entry.main
  intro a onStack
  have separate := (frameApart entry onStack).1
  unfold mainRegion at separate
  rw [image_length] at separate
  exact separate

theorem thunk_loaded {target : Target} {api : Address} {s : State} {m : Memory}
    (entry : Entry target api s) (frame : Frame s m target) :
    Loaded (importWords target) (importPC target s.pc) m := by
  have extent : 4 * (importWords target).length = 12 := by cases target <;> decide +kernel
  refine loaded_frame frame ?_ ?_ entry.imported
  · rw [extent]
    exact entry.importValid
  · intro a onStack
    rw [extent]
    exact (frameApart entry onStack).2.1

end Discv5.ShellNow.ARM64.System
