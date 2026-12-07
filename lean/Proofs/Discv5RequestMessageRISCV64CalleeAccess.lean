import Proofs.Discv5RequestMessageRISCV64Access
import Proofs.Discv5RequestMessageRISCV64StoreCall
import Proofs.Discv5RequestMessageRISCV64UIntCall

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem store_accesses_granted {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List StoreBE.RISCV64.Access} (entry : Entry p initial base)
    (checked : Equal StoreBE.RISCV64.requirements)
    (child : StoreBE.RISCV64.Entry (storeLayout p) (storeTarget base) s)
    (run : StoreBE.RISCV64.Call (storeTarget base) s t trace)
    (loan : ∀ a, (StoreBE.RISCV64.output s).Contains a → (temporary initial).Contains a) :
    TraceGranted p initial base (trace.map storeAccess) := by
  obtain ⟨fetch, stores, _, _⟩ := checked.memorySafety (storeLayout p) (storeTarget base) s t trace child run
  intro event member
  obtain ⟨selected, seen, rfl⟩ := List.mem_map.mp member
  have exactTrace := store_trace_exact child run
  have normalized : selected ∈ StoreBE.RISCV64.publicTrace (storeTarget base) (StoreBE.RISCV64.pointer s)
      (StoreBE.RISCV64.output s).size := exactTrace ▸ seen
  obtain ⟨i, fit, located⟩ := StoreBE.RISCV64.trace_pcs normalized
  have valid := entry.codeValid (storeCode base) (by simp [code])
  have body : (storeCode base).Contains selected.pc := by
    have span := regionSpan valid (offset := i) (width := 1) (by change i + 1 ≤ 24; omega) 0 (by decide)
    rw [located]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span
  refine ⟨⟨storeCode base, by simp [code], body⟩, ?_, ?_, ?_⟩
  · intro granule present j offset
    exact exec_granted entry ⟨storeCode base, by simp [code], (fetch selected seen granule present).1 j offset⟩
  · intro _ _ impossible
    contradiction
  · intro addr width writes j fitJ
    change selected.write.map (fun a => (a, 1)) = some (addr, width) at writes
    cases emitted : selected.write with
    | none => simp [emitted] at writes
    | some pos =>
      simp only [emitted, Option.map_some, Option.some.injEq, Prod.mk.injEq] at writes
      obtain ⟨rfl, rfl⟩ := writes
      have hit : pos ∈ trace.filterMap StoreBE.RISCV64.Access.write :=
        List.mem_filterMap.mpr ⟨selected, seen, emitted⟩
      have bounds := singleWriteSpan (loan pos (stores pos hit).1)
      exact work_granted entry ⟨temporary initial, by simp [owned], bounds j fitJ⟩

theorem uint_accesses_granted {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List RLPUInt.RISCV64.Access} (entry : Entry p initial base)
    (checked : Equal RLPUInt.RISCV64.requirements)
    (child : RLPUInt.RISCV64.Entry (storeLayout p) s (uintTarget base))
    (run : RLPUInt.RISCV64.Completed (storeLayout p) (uintTarget base) s t trace)
    (loan : ∀ a, (RLPUInt.RISCV64.output s).Contains a → (temporary initial).Contains a) :
    TraceGranted p initial base (trace.map uintAccess) := by
  obtain ⟨safe, _, _⟩ := checked.memorySafety (storeLayout p) s (uintTarget base) t trace child run
  intro event member
  obtain ⟨selected, seen, rfl⟩ := List.mem_map.mp member
  obtain ⟨pc, fetched, stored⟩ := safe selected seen
  refine ⟨⟨uintCode base, by simp [code], pc⟩, ?_, ?_, ?_⟩
  · intro granule present j offset
    exact exec_granted entry ⟨uintCode base, by simp [code], (fetched granule present).1 j offset⟩
  · intro _ _ impossible
    contradiction
  · intro addr width writes j fitJ
    change selected.write.map (fun w => (w.1, 1)) = some (addr, width) at writes
    cases emitted : selected.write with
    | none => simp [emitted] at writes
    | some pair =>
      obtain ⟨pos, byte⟩ := pair
      simp only [emitted, Option.map_some, Option.some.injEq, Prod.mk.injEq] at writes
      obtain ⟨rfl, rfl⟩ := writes
      have bounds := singleWriteSpan (loan pos (stored pos byte emitted).1)
      exact work_granted entry ⟨temporary initial, by simp [owned], bounds j fitJ⟩

end Discv5.RequestMessage.RISCV64
