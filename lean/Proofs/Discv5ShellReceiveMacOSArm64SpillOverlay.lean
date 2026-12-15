import Proofs.Discv5ShellReceiveMacOSArm64NestedSlot

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.Zero.ARM64 (Within)

namespace Binding

variable {slide stack : Address} {i : Image (BitVec 32)} {edits : ByteEdits}


open Discv5.StoreBE.ARM64 (write8_commute writeBytes_commute_patch)
open Discv5.Bucket.ARM64 (write64_bytes)
open Cleanup (spills)

theorem write8_shadow (m : Memory) (a : Address) (b v : BitVec 8) :
    (m.write8 a b).write8 a v = m.write8 a v := by
  ext p
  by_cases same : p = a
  · subst p
    cases h : m.cells a with
    | none => simp [Memory.write8,Memory.rawPerm,h]
    | some pair =>
      obtain ⟨perm,value⟩ := pair
      cases perm <;> simp [Memory.write8,Memory.rawPerm,h]
  simp [Memory.write8,same]

theorem bytes_shadow (m : Memory) (a p : Address) (b : BitVec 8) (bs : List (BitVec 8))
    (inside : Within p bs.length a) :
    (m.write8 a b).writeBytes p bs = m.writeBytes p bs := by
  induction bs generalizing m p with
  | nil => obtain ⟨i,hi,_⟩ := inside; contradiction
  | cons v vs ih =>
    simp only [Memory.writeBytes]
    by_cases same : a = p
    · rw [same,write8_shadow]
    rw [write8_commute _ _ _ _ _ same]
    apply ih
    rcases inside with ⟨_|j,hj,eq⟩
    · simp at eq;contradiction
    refine ⟨j,by simpa using hj,?_⟩
    rw [eq,BitVec.add_assoc,Nat.add_comm j,BitVec.ofNat_add]

open scoped Classical in
theorem spill_edit (m : Memory) (stack fd link a : Address) (b : BitVec 8) :
    spills (m.write8 a b) stack fd link =
      (if _ : Clear stack a then (spills m stack fd link).write8 a b else spills m stack fd link) := by
  classical
  unfold spills
  simp only [write64_bytes]
  by_cases left : Within (stack-16) 8 a
  · rw [dif_neg (fun h => h.2 left),bytes_shadow _ _ _ _ _ left]
  rw [writeBytes_commute_patch _ _ a (Discv5.Bucket.ARM64.wordBytes fd) _ (fun j hj eq => left ⟨j,hj,eq⟩)]
  by_cases right : Within (stack-16+8) 8 a
  · rw [dif_neg (fun h => h.1 right),bytes_shadow _ _ _ _ _ right]
  rw [dif_pos ⟨right,left⟩,writeBytes_commute_patch _ _ a (Discv5.Bucket.ARM64.wordBytes link) _ (fun j hj eq => right ⟨j,hj,eq⟩)]

theorem spill_overlay (edits : ByteEdits) (m : Memory) (stack fd link : Address) :
    spills (overlay edits m) stack fd link =
      overlay (trim stack edits) (spills m stack fd link) := by
  classical
  induction edits using ByteEdits.from_end with
  | nil => rfl
  | append_singleton xs w ih =>
    rw [overlay_append]
    change spills ((overlay xs m).write8 w.1 w.2) _ _ _ = _
    rw [spill_edit]
    by_cases safe : Clear stack w.1
    · have eq : trim stack (xs ++ [w]) = trim stack xs ++ [w] := by simp [trim,safe]
      rw [dif_pos safe,ih,eq,overlay_append];rfl
    have eq : trim stack (xs ++ [w]) = trim stack xs := by simp [trim,safe]
    rw [dif_neg safe,ih,eq]

end Binding

end Discv5.ShellReceive.MacOS.ARM64
