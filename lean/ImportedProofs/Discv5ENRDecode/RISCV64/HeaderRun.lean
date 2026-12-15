import ImportedProofs.Discv5ENRDecode.RISCV64.HeaderSchedule

set_option linter.unusedSimpArgs false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

namespace Discv5.RLPHeader.RISCV64.Scheduled

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (Placement patchRAM virtualMemory)
open Discv5.StoreBE (bitCount)


open Discv5.Reseed.RISCV64
variable {layout : TranslatedMemory} {ram : Address → Prop}
  {p : Placement} {base : Address} {initial s t : Machine} {events : List Access}

theorem text_offset (valid : (textRegion base).Valid) {i : Nat} (hi : i < 68) :
    (textRegion base).Contains (base + BitVec.ofNat 64 i) := by
  change base.toNat + 68 ≤ 2^64 at valid
  simp only [Region.Contains, textRegion, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + i < 2^64 by omega)]
  omega

theorem pcs (valid : (textRegion base).Valid) (run : Retires p base s events t) :
    ∀ ev ∈ events, (textRegion base).Contains ev.pc := by
  induction run with
  | done => simp
  | next site member _ _ _ _ _ _ _ ih =>
    intro ev h
    rcases List.mem_cons.mp h with rfl | rest
    · exact text_offset valid (i := site.offset) (by have := (site_geometry member).2.2; omega)
    · exact ih ev rest

structure Run (layout : TranslatedMemory) (ram : Address → Prop) (p : Placement) (base : Address)
    (m : Machine) (peers : List (Option (PeerWrite layout ram))) (out : Machine) : Prop where
  entry : Entry p m base
  path : Interleaved layout ram p base m peers (callTrace m base) out
  serial : ∃ last, Completed p base m last (callTrace m base) ∧
    out = applyHistory peers.reverse last

theorem execute (entry : Entry p s base) (auth : Authority layout ram p base s) :
    ∃ last, Completed p base s last (callTrace s base) ∧ PreservesSlots s last ∧
      (callTrace s base).length ≤ 74 ∧
      ∀ peers : List (Option (PeerWrite layout ram)), peers.length = (callTrace s base).length →
        Run layout ram p base s peers (applyHistory peers.reverse last) := by
  obtain ⟨last, path, ret, _⟩ := uniform_replay entry
  have complete : Completed p base s last (callTrace s base) :=
    ⟨path.serial, ret, fun ev seen eq => entry.linkOutside (eq ▸ pcs entry.codeExtent path.serial ev seen)⟩
  obtain ⟨_, _, _, bound, unique⟩ :=
    _root_.RISCV64.discv5_rlp_header.equal.termination p s base entry
  refine ⟨last, complete, path.slots, (unique _ _ complete).2.symm ▸ bound, ?_⟩
  intro peers count
  refine ⟨entry, ?_, last, complete, rfl⟩
  simpa only [List.append_nil, applyHistory] using path.schedule auth peers [] count

end Discv5.RLPHeader.RISCV64.Scheduled
