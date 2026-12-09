import Proofs.Discv5CandidateInsertX86_64Capacity
import Proofs.Discv5CandidateInsertX86_64CloserLift
import Equal.Discv5CopyX86_64

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def copyAccess (e : Discv5.Copy.X86_64.Observation) : Access :=
  ⟨e.fetch, e.width, e.read, e.write.map (fun p => (p, 1))⟩

theorem copy_fetch_offset {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Copy.X86_64.fetch base s = some i) :
    (s.rip - base).toNat ∈ Discv5.Copy.X86_64.offsets := by
  unfold Discv5.Copy.X86_64.fetch at fetched
  dsimp only at fetched
  split at fetched
  · assumption
  · contradiction

theorem copy_fetch_instruction {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Copy.X86_64.fetch base s = some i) : i ∈ Discv5.Copy.X86_64.instructions := by
  unfold Discv5.Copy.X86_64.fetch at fetched
  dsimp only at fetched
  split at fetched
  · exact Discv5.Copy.X86_64.decode_member fetched
  · contradiction

theorem copy_shape {s : Cpu} {i : Instr} (member : i ∈ Discv5.Copy.X86_64.instructions) :
    observe s i = copyAccess (Discv5.Copy.X86_64.observe s i) := by
  simp only [Discv5.Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    simp [observe, copyAccess, Discv5.Copy.X86_64.observe, Discv5.Copy.X86_64.loadCounter,
      Discv5.Copy.X86_64.copyBytes, Discv5.Copy.X86_64.setResult, Discv5.Copy.X86_64.ret] <;>
    split <;> rfl

theorem copy_site_position {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Copy.X86_64.fetch (copyPC base) s = some i) :
    ∃ off : Nat, off ∈ Discv5.Copy.X86_64.offsets ∧ s.rip = copyPC base + BitVec.ofNat 64 off := by
  let off := (s.rip - copyPC base).toNat
  refine ⟨off, copy_fetch_offset fetched, ?_⟩
  change s.rip = copyPC base + BitVec.ofNat 64 (s.rip - copyPC base).toNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem copy_outer_fetch {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Copy.X86_64.fetch (copyPC base) s = some i) :
    fetch base s = none ∧ Discv5.CandidateFind.X86_64.fetch (findPC base) s = none ∧
      Discv5.Model.Closer.X86_64.fetch (closerPC base) s = none := by
  obtain ⟨off, member, pc⟩ := copy_site_position fetched
  have callerDelta : copyPC base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off - 11264#64 := by
    simpa [copyPC] using relative_cancel base 11264#64 (BitVec.ofNat 64 off)
  have findDelta : copyPC base + BitVec.ofNat 64 off - findPC base = BitVec.ofNat 64 off - 11104#64 := by
    simpa [copyPC, findPC, BitVec.sub_eq_add_neg] using relative_difference base (BitVec.ofNat 64 off) 11264#64 160#64
  have equalDelta : copyPC base + BitVec.ofNat 64 off - equalPC base = BitVec.ofNat 64 off - 32#64 := by
    simpa [copyPC, equalPC, BitVec.sub_eq_add_neg] using relative_difference base (BitVec.ofNat 64 off) 11264#64 11232#64
  have closerDelta : copyPC base + BitVec.ofNat 64 off - closerPC base = BitVec.ofNat 64 off - 11200#64 := by
    simpa [copyPC, closerPC, BitVec.sub_eq_add_neg] using relative_difference base (BitVec.ofNat 64 off) 11264#64 64#64
  have absentCaller : ∀ j ∈ Discv5.Copy.X86_64.offsets,
      (BitVec.ofNat 64 j - 11264#64).toNat ∉ offsets := by decide +kernel
  have absentFind : ∀ j ∈ Discv5.Copy.X86_64.offsets,
      ¬(BitVec.ofNat 64 j - 11104#64).toNat < Discv5.CandidateFind.Image.x86_64Bytes.length := by decide +kernel
  have absentEqual : ∀ j ∈ Discv5.Copy.X86_64.offsets,
      Discv5.Model.ByteEqual.X86_64.siteAt (BitVec.ofNat 64 j - 32#64).toNat = none := by decide +kernel
  have absentCloser : ∀ j ∈ Discv5.Copy.X86_64.offsets,
      Discv5.Model.Closer.X86_64.siteAt (BitVec.ofNat 64 j - 11200#64).toNat = none := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · unfold fetch
    rw [pc, callerDelta, if_neg (absentCaller off member)]
  · unfold Discv5.CandidateFind.X86_64.fetch
    rw [pc, findDelta, if_neg (absentFind off member), find_target]
    unfold Discv5.Model.ByteEqual.X86_64.fetch
    rw [pc, equalDelta, absentEqual off member]
    rfl
  · unfold Discv5.Model.Closer.X86_64.fetch
    rw [pc, closerDelta, absentCloser off member]
    rfl

theorem inlineCopy {a : Authority} {initial s t : Cpu} {stop : Address} {events : List Discv5.Copy.X86_64.Observation}
    (entry : Entry a initial) (run : Discv5.Copy.X86_64.Retires (copyPC initial.rip) stop s events t) :
    NativeTrace initial.rip (continuation initial) s (events.map copyAccess) t := by
  induction run with
  | done => exact .done _
  | @next current final instruction tail live running fetched rest ih =>
    obtain ⟨off, member, pc⟩ := copy_site_position fetched
    have region : (⟨copyPC initial.rip, Discv5.Copy.Image.x86_64.length⟩ : Region) ∈ code initial.rip := by simp [code]
    have valid := entry.codeValid _ region
    have bound : ∀ j ∈ Discv5.Copy.X86_64.offsets, j < Discv5.Copy.Image.x86_64.length := by decide +kernel
    have within : (⟨copyPC initial.rip, Discv5.Copy.Image.x86_64.length⟩ : Region).Contains current.rip := by
      rw [pc]
      exact offset_in valid (bound off member)
    have away : current.rip ≠ continuation initial := fun hit => entry.returnOutside _ (List.mem_append_left _ region) (hit ▸ within)
    obtain ⟨caller, finder, closer⟩ := copy_outer_fetch fetched
    have native : nativeFetch initial.rip current = some instruction := by
      simp only [nativeFetch, caller, finder, closer, Option.orElse_none, fetched]
    have stepTrace := NativeTrace.next away live native ih
    rw [copy_shape (copy_fetch_instruction fetched)] at stepTrace
    simpa only [List.map_cons] using stepTrace

end Discv5.CandidateInsert.X86_64
