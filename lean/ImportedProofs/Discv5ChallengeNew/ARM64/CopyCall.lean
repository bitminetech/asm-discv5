import ImportedProofs.Discv5ChallengeNew.ARM64.Loans

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)

set_option maxRecDepth 12000

theorem within_region {r : Region} (valid : r.Valid) {p : Word}
    (inside : Copy.ARM64.Within r.base r.bytes p) : r.Contains p := by
  obtain ⟨i, hi, rfl⟩ := inside
  exact caller_region_contains_offset _ valid i hi

theorem region_within {r : Region} {p : Word}
    (inside : r.Contains p) : Copy.ARM64.Within r.base r.bytes p :=
  ⟨(p - r.base).toNat, by
    rw [BitVec.toNat_sub_of_le inside.1]
    have := inside.2
    have := inside.1
    omega, (address_reconstruct _ _).symm⟩

structure CopyCall (s v : State) (source : Region) (off resume : Nat) : Prop where
  pc : v.pc = copyBase s.pc
  link : v.readReg64 .lr = site s.pc resume
  live : v.status = .Running
  spAlign : v.sp.toNat % 16 = 0
  mem : Frame s v.mem
  sourceArg : v.readReg64 .x1 = source.base
  destArg : v.readReg64 .x0 = (regionSlice (slotLoan s) off source.bytes).base
  size : (v.readReg64 .x2).toNat = source.bytes

theorem copy_entry {s v : State} {sha calls src off resume} (entry : Entry s sha calls)
    (call : CopyCall s v src off resume) (source : src ∈ dataRegions s)
    (fits : off + src.bytes ≤ 135) (resumeFit : resume + 4 ≤ 252)
    (resumeAligned : resume % 4 = 0) : Copy.ARM64.Entry v := by
  let dst := regionSlice (slotLoan s) off src.bytes
  have cv := entry.codeValid (copyCode s) (by simp [codeRegions, copyCode])
  have sv := entry.readValid src source
  have dv := regionSlice_valid (slotLoan s) off src.bytes entry.slotValid (by
    change off + src.bytes ≤ 136
    omega)
  have er := return_grant entry call.mem resume resumeAligned resumeFit
  refine ⟨⟨⟨call.pc ▸ call.mem.copyLoaded entry, call.live, ?_⟩,
    rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, call.spAlign, ?_, ?_⟩
  · unfold Copy.ARM64.continuation
    rw [call.pc, call.link]
    exact fun h => return_outside_copy entry resume (by omega) (within_region cv h)
  · unfold Copy.ARM64.size
    rw [call.destArg, call.size]
    exact call.mem.write_slice entry entry.slotValid
      (fun p hp => ⟨slotLoan s, by simp, hp⟩) off src.bytes (by
        change off + src.bytes ≤ 136
        omega)
  · unfold Copy.ARM64.size
    rw [call.sourceArg, call.size]
    simpa using call.mem.keepsSharedRead entry source (Nat.le_refl src.bytes)
  · intro p read written
    rw [call.pc] at read
    unfold Copy.ARM64.size at written
    rw [call.destArg, call.size] at written
    exact entry.separated p (written_in_exclusive (slot_in_written entry fits (within_region dv written)))
      (shared_code (by simp [codeRegions, copyCode]) (within_region cv read))
  · intro p read written
    unfold Copy.ARM64.size at read written
    rw [call.sourceArg, call.size] at read
    rw [call.destArg, call.size] at written
    exact entry.separated p (written_in_exclusive (slot_in_written entry fits (within_region dv written)))
      (shared_data source (within_region sv read))
  · rw [call.pc]
    exact cv
  · unfold Copy.ARM64.source Copy.ARM64.size
    rw [call.sourceArg, call.size]
    exact sv
  · unfold Copy.ARM64.destination Copy.ARM64.size
    rw [call.destArg, call.size]
    exact dv
  · simpa [Copy.ARM64.continuation, call.link] using er.1
  · simpa [Copy.ARM64.continuation, call.link] using er.2

theorem copy_advance {s v : State} {sha calls src off resume} (entry : Entry s sha calls)
    (call : CopyCall s v src off resume) (source : src ∈ dataRegions s)
    (fits : off + src.bytes ≤ 135) (resumeFit : resume + 4 ≤ 252)
    (resumeAligned : resume % 4 = 0) :
    let dst := regionSlice (slotLoan s) off src.bytes
    ∃ t events, Copy.ARM64.Completed v t events ∧ t.pc = site s.pc resume ∧
      Copy.ARM64.kept t = Copy.ARM64.kept v ∧
      t.readReg64 .x0 = dst.base + BitVec.ofNat 64 dst.bytes ∧
      Copy.ARM64.readBytes t.mem dst.base dst.bytes = Copy.ARM64.readBytes v.mem src.base src.bytes ∧
      (∀ p, ¬dst.Contains p → t.mem.cells p = v.mem.cells p) ∧ Frame s t.mem ∧
      (∀ event ∈ events, Copy.ARM64.Granted v event) ∧ events.length ≤ 5 * src.bytes + 4 := by
  dsimp only
  have admitted := copy_entry entry call source fits resumeFit resumeAligned
  let checked := _root_.ARM64.discv5_copy.equal
  obtain ⟨t, events, done, _, _, bound, _, _⟩ := checked.termination v admitted
  have ⟨pc, kept⟩ := checked.abi v t events admitted done
  have ⟨dst, bytes⟩ := checked.reference v t events admitted done
  have ⟨grant, unchanged, perms⟩ := checked.memorySafety v t events admitted done
  unfold Copy.ARM64.destination Copy.ARM64.size at dst unchanged
  unfold Copy.ARM64.destination Copy.ARM64.source Copy.ARM64.size at bytes
  unfold Copy.ARM64.size at bound
  rw [call.destArg, call.size] at dst unchanged
  rw [call.sourceArg, call.destArg, call.size] at bytes
  rw [call.size] at bound
  have dv := regionSlice_valid (slotLoan s) off src.bytes entry.slotValid (by
    change off + src.bytes ≤ 136
    omega)
  have outside (p : Word) (h : ¬(regionSlice (slotLoan s) off src.bytes).Contains p) :
      t.mem.cells p = v.mem.cells p :=
    unchanged p (fun hp => h (within_region dv hp))
  have after : Frame s t.mem :=
    call.mem.advance (fun p h => outside p (fun hp => h (slot_in_written entry fits hp))) perms
  exact ⟨t, events, done, pc.trans call.link, kept, dst, bytes, outside, after, grant, bound⟩

end Discv5.ChallengeNew.ARM64
