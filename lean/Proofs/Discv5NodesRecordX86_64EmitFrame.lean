import Proofs.Discv5NodesRecordX86_64EmitKeep
import Proofs.Discv5NodesRecordActionSpace
import Proofs.Discv5NodesRecordX86_64Emit

namespace Discv5.NodesRecord.EmitX86_64
open Discv5.Baseline
open Discv5.EmitFound.X86_64
open Discv5.NodesRecord.X86_64 (Retained)
open Discv5.OnAddNode.X86_64 (reader)
open X86

variable {l : Layout} {d : Descriptor l} {s u t : Cpu} {r : ENRDecode.CheckedRecord}

theorem emit_spill (v : l.Valid) (target : l.target = .x86_64)
    (sp : s.regs.rsp = l.childSP) (a : Address) (hit : LocalWrite s a) : l.childStack.Contains a := by
  rcases hit with h | h
  · rw [stack,sp] at h
    exact (Layout.child_loan v (n := 64) (by rw [target]; decide)).2 a h
  · rw [actionStack,sp,Region.Contains] at h
    apply (Layout.child_loan v (n := 128) (by rw [target]; decide)).2
    change (l.childSP-128#64).toNat ≤ a.toNat ∧ a.toNat < (l.childSP-128#64).toNat + 128
    change (l.childSP-128#64).toNat ≤ a.toNat ∧ a.toNat < (l.childSP-128#64).toNat + 64 at h
    omega

theorem emit_cells (v : l.Valid) (target : l.target = .x86_64)
    (sp : s.regs.rsp = l.childSP)
    (bufferAt : Action.X86_64.buffer s = l.actions.base)
    (capacity : Action.X86_64.capacity s = l.actions.size)
    (cache : Cache s r.record) (result : EmitFound.X86_64.Result s t r.record)
    (a : Address) (localMiss : ¬l.childStack.Contains a) (away : ¬l.actions.Contains a) :
    t.mem.read a = s.mem.read a := by
  have stackMiss : ¬LocalWrite s a := fun hit => localMiss (emit_spill v target sp a hit)
  unfold EmitFound.X86_64.Result at result
  cases status : EmitFound.reference (Action.X86_64.capacity s) (Action.X86_64.used s) (idBytes s) r.record with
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
      rw [actionBytes,Action.X86_64.output,bufferAt,← len] at hit
      exact away (room.2 a hit)
    · intro hit
      rw [usedWord,Action.X86_64.countField,bufferAt] at hit
      exact away ((count_space v).2 a hit)

theorem frame (v : l.Valid) (target : l.target = .x86_64)
    (sp : u.regs.rsp = l.childSP)
    (bufferAt : Action.X86_64.buffer u = l.actions.base)
    (capacity : Action.X86_64.capacity u = l.actions.size)
    (cache : Cache u r.record) (result : EmitFound.X86_64.Result u t r.record)
    (keep : Retained d s u) :
    Retained d s t ∧ InputsSame l (reader t) (reader u) := by
  have outside := emit_cells (r := r) v target sp bufferAt capacity cache result
  refine ⟨⟨fun a out => (outside a out.decoder out.actions).trans (keep.cells a out)⟩,?_⟩
  intro a hit
  obtain ⟨child,other⟩ := input_separate v hit
  exact outside a child other

end Discv5.NodesRecord.EmitX86_64
