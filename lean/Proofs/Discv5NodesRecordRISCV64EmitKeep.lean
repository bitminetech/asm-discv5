import Proofs.Discv5NodesRecordRISCV64EmitPlatform
import Proofs.Discv5NodesRecordActionSpace

namespace Discv5.NodesRecord.EmitRISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.EmitFound.RISCV64
open Discv5.NodesRecord.RISCV64 (emit_spill Live emit_kept)
open Discv5.OnAddNode.RISCV64 (reader)

variable {l : Layout} {p : Placement} {s t : Machine} {r : ENRDecode.CheckedRecord}

theorem platform (kept : Kept s t) (ram : RAMFrame p.ordinary s t) : Live p s t :=
  ⟨emit_kept kept,ram⟩

theorem emit_cells (v : l.Valid) (target : l.target = .riscv64)
    (sp : s.regs.get? .x2 = some l.childSP)
    (bufferAt : Action.RISCV64.buffer p s = l.actions.base)
    (capacity : Action.RISCV64.capacity p s = l.actions.size)
    (cache : Cache p s r.record) (result : EmitFound.RISCV64.Result p s t r.record)
    (a : Address) (away : ∀ b, l.childStack.Contains b ∨ l.actions.Contains b → p.physical b ≠ a) :
    t.mem[a.toNat]? = s.mem[a.toNat]? := by
  have stackMiss : ¬privatePhysical p s a := by
    rintro ⟨b,hit,eq⟩
    exact away b (.inl (emit_spill v target sp b hit)) eq
  unfold EmitFound.RISCV64.Result at result
  cases status : expected p s r.record with
  | none =>
    rw [status] at result
    exact result a stackMiss
  | some record =>
    rw [status] at result
    obtain ⟨wire,encoded,len,_⟩ := cache.encoded
    rw [expected,capacity] at status
    have room := action_space (r := r) v encoded status
    apply result.2 a stackMiss
    rintro ⟨b,hit,eq⟩
    apply away b (.inr ?_) eq
    rcases hit with h | h
    · rw [outputRegion,Action.RISCV64.output,bufferAt,← len] at h
      exact room.2 b h
    · rw [countRegion,Action.RISCV64.countField,bufferAt] at h
      exact (count_space v).2 b h

end Discv5.NodesRecord.EmitRISCV64
