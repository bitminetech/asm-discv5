import Proofs.Discv5NodesRecordARM64EmitKeep
import Proofs.Discv5NodesRecordActionSpace
import Proofs.Discv5NodesRecordARM64Emit

namespace Discv5.NodesRecord.EmitARM64
open Discv5.Baseline
open Discv5.EmitFound.ARM64
open Discv5.NodesRecord.ARM64 (Retained)
open Discv5.OnAddNode.ARM64 (reader)
open Arm64

variable {l : Layout} {s u t : State} {r : ENRDecode.CheckedRecord}

theorem emit_spill (v : l.Valid) (target : l.target = .arm64)
    (sp : s.sp = l.childSP) (a : Address) (hit : LocalWrite s a) : l.childStack.Contains a := by
  rcases hit with h | h
  · rw [stack,sp] at h
    exact (Layout.child_loan v (n := 96) (by rw [target]; decide)).2 a h
  · rw [actionStack,sp,Region.Contains] at h
    apply (Layout.child_loan v (n := 192) (by rw [target]; decide)).2
    change (l.childSP-192#64).toNat ≤ a.toNat ∧ a.toNat < (l.childSP-192#64).toNat + 192
    change (l.childSP-192#64).toNat ≤ a.toNat ∧ a.toNat < (l.childSP-192#64).toNat + 96 at h
    omega

theorem emit_cells (v : l.Valid) (target : l.target = .arm64)
    (sp : s.sp = l.childSP)
    (bufferAt : Action.ARM64.buffer s = l.actions.base)
    (capacity : Action.ARM64.capacity s = l.actions.size)
    (cache : Cache s r.record) (result : EmitFound.ARM64.Result s t r.record)
    (a : Address) (localMiss : ¬l.childStack.Contains a) (away : ¬l.actions.Contains a) :
    t.mem.cells a = s.mem.cells a := by
  have stackMiss : ¬LocalWrite s a := fun hit => localMiss (emit_spill v target sp a hit)
  unfold EmitFound.ARM64.Result at result
  cases status : EmitFound.reference (Action.ARM64.capacity s) (Action.ARM64.used s) (idBytes s) r.record with
  | none =>
    rw [status] at result
    exact result a stackMiss
  | some record =>
    rw [status] at result
    obtain ⟨wire,encoded,len,_⟩ := cache.encoded
    rw [capacity] at status
    have room := action_space (r := r) v encoded status
    apply result.2 a stackMiss
    · intro hit
      rw [actionBytes,Action.ARM64.output,bufferAt,← len] at hit
      exact away (room.2 a hit)
    · intro hit
      rw [usedWord,Action.ARM64.countField,bufferAt] at hit
      exact away ((count_space v).2 a hit)

theorem frame (v : l.Valid) (target : l.target = .arm64)
    (sp : u.sp = l.childSP)
    (bufferAt : Action.ARM64.buffer u = l.actions.base)
    (capacity : Action.ARM64.capacity u = l.actions.size)
    (cache : Cache u r.record) (result : EmitFound.ARM64.Result u t r.record)
    (keep : Retained l s u)
    (perm : ∀ a, t.mem.perm a = u.mem.perm a) :
    Retained l s t ∧ InputsSame l (reader t) (reader u) := by
  have outside := emit_cells (r := r) v target sp bufferAt capacity cache result
  refine ⟨⟨fun a out => (outside a out.decoder out.actions).trans (keep.cells a out),
    fun a => (perm a).trans (keep.perm a)⟩,?_⟩
  intro a hit
  obtain ⟨child,other⟩ := input_separate v hit
  change t.mem.read8 a = u.mem.read8 a
  rw [Memory.read8,Memory.read8,outside a child other]

end Discv5.NodesRecord.EmitARM64
