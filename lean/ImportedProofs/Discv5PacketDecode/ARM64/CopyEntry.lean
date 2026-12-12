import ImportedProofs.Discv5PacketDecode.ARM64.Copy
import Proofs.ARM64.ImportedLoadedWords

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem within_region {r : Region} (valid : r.Valid) {p : Addr} (inside : Within r.base r.bytes p) :
    r.Contains p := by
  obtain ⟨i, hi, rfl⟩ := inside
  exact caller_region_contains_offset _ valid _ hi

theorem region_within {r : Region} {p : Addr} (inside : r.Contains p) : Within r.base r.bytes p :=
  ⟨(p - r.base).toNat, by
    rw [BitVec.toNat_sub_of_le inside.1]
    have := inside.1
    have := inside.2
    omega, (address_reconstruct _ _).symm⟩

theorem span_valid {p : Program} {m : Memory} (code : p.CodeLoaded m) :
    (⟨p.base, p.code.length⟩ : Region).Valid := (codeLoaded_iff.mp code).2.1

theorem actual_fetch {p : Program} {m : Memory} {pc : Addr} {op : Instr}
    (loaded : p.CodeLoaded m) (fetched : p.fetch pc = some op) :
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true := by
  have live := loaded_fetch_of_fetch loaded fetched
  unfold Program.fetchMem at live
  split at live
  · contradiction
  split at live
  · contradiction
  rename_i aligned
  simp only [not_not] at aligned
  split at live
  · contradiction
  rename_i grant
  exact ⟨aligned, by simpa using grant⟩

private theorem copy_word_offsets : ∀ i : Fin 12,
    (Discv5.Copy.ARM64.program 0).readWordOff (4 * i.val) = some Discv5.Copy.ARM64.words[i.val]! := by
  decide +kernel

private theorem image_loaded {m : Memory} {base : Addr}
    (code : (Discv5.Copy.ARM64.program base).CodeLoaded m) :
    Discv5.Copy.ARM64.ImageLoaded base m := by
  intro i
  let pc := base + BitVec.ofNat 64 (4 * i.val)
  change pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Discv5.Copy.ARM64.words[i.val]!
  have raw : (Discv5.Copy.ARM64.program base).readWordOff (4 * i.val) =
      some Discv5.Copy.ARM64.words[i.val]! := copy_word_offsets i
  have fetch : pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true :=
    actual_fetch (p := Discv5.Copy.ARM64.program base) (pc := pc) code (copy_fetch base i)
  have bytes : m.read32 pc = Discv5.Copy.ARM64.words[i.val]! :=
    loaded_readWord (prog := Discv5.Copy.ARM64.program base) (off := 4 * i.val) code raw
  exact ⟨fetch.1, fetch.2, bytes⟩

theorem copy_actual_entry (s : State) {caller : Program} {continuationOp : Instr}
    (callerLoaded : caller.CodeLoaded s.mem) (resume : caller.fetch (s.readReg64 .lr) = some continuationOp)
    (code : (Discv5.Copy.ARM64.program s.pc).CodeLoaded s.mem) (live : s.status = .Running)
    (stack : s.sp.toNat % 16 = 0)
    (source : Readable s.mem ⟨Discv5.Copy.ARM64.source s, Discv5.Copy.ARM64.size s⟩)
    (dest : Writable s.mem ⟨Discv5.Copy.ARM64.destination s, Discv5.Copy.ARM64.size s⟩)
    (resumeApart : ¬(⟨s.pc, 48⟩ : Region).Contains (s.readReg64 .lr))
    (codeApart : (⟨s.pc, 48⟩ : Region).Disjoint ⟨Discv5.Copy.ARM64.destination s, Discv5.Copy.ARM64.size s⟩)
    (dataApart : (⟨Discv5.Copy.ARM64.source s, Discv5.Copy.ARM64.size s⟩ : Region).Disjoint
      ⟨Discv5.Copy.ARM64.destination s, Discv5.Copy.ARM64.size s⟩) : Discv5.Copy.ARM64.Entry s := by
  have codeValid : (⟨s.pc, 48⟩ : Region).Valid := span_valid code
  obtain ⟨aligned, executable⟩ := actual_fetch callerLoaded resume
  refine ⟨⟨⟨image_loaded code, live, fun hit => resumeApart (within_region codeValid hit)⟩,
      rfl, ?_, ?_, ?_, ?_⟩, codeValid, source.valid, dest.valid, stack, aligned, executable⟩
  · have writable := caller_region_write _ _ dest.valid dest.writes 0 (Discv5.Copy.ARM64.size s) (by simp)
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using writable
  · have readable := caller_region_read _ _ source.valid source.bytes 0 (Discv5.Copy.ARM64.size s) (by simp)
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using readable
  · intro p hit write
    exact codeApart p ⟨within_region codeValid hit, within_region dest.valid write⟩
  · intro p read write
    exact dataApart p ⟨within_region source.valid read, within_region dest.valid write⟩

end Discv5.PacketDecode.ARM64
