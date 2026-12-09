import Proofs.Discv5WakeupRISCV64Boundary
import Proofs.Discv5ActionRISCV64Data

namespace Discv5.Wakeup.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Action.RISCV64 (region_span)

theorem geometry {site : Site} (inside : site ∈ sites) :
    site.offset % 2 = 0 ∧ site.offset + 4 ≤ 142 := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def half (i : Nat) : BitVec 16 := image[i+1]!.toBitVec ++ image[i]!.toBitVec

private theorem fetch_result {site : Site} (inside : site ∈ sites) :
    (if isRVC (half site.offset) then .F_RVC (half site.offset)
      else .F_Base (half (site.offset + 2) ++ half site.offset)) = site.encoding.fetchResult := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem caller_loaded {p : Placement} {s t : Machine} {base : Address} (entry : FrameEntry p s base)
    (frame : Frame p s t) : Loaded p t base := by
  intro i hi
  rw [exact_extent] at hi
  have inside : (callerCode base).Contains (base + BitVec.ofNat 64 i) := by
    have span := region_span entry.callerValid (off := i) (n := 1) (by change i+1 ≤ 142; omega)
    simpa using span 0 (by decide)
  have untouched := frame.outside (p.physical (base + BitVec.ofNat 64 i)) (fun ⟨loan, grant, eq⟩ =>
    grant.elim (fun write => entry.platform.codeBlind _ loan inside write eq.symm)
      (fun nested => entry.platform.nestedCodeBlind _ loan inside nested eq.symm))
  have unchanged := congrArg (fun b : Option (BitVec 8) => b.getD 0) untouched
  exact unchanged.trans (entry.loaded i (by rw [exact_extent]; exact hi))

theorem half_loaded {p : Placement} {s : Machine} {base : Address}
    (loaded : Loaded p s base) (off : Nat) (fit : off + 2 ≤ 142) :
    mappedBytes (view p s) (base + BitVec.ofNat 64 off) 2 = half off := by
  rw [mappedBytes_two, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [loaded (off+1) (by rw [exact_extent]; omega), loaded off (by rw [exact_extent]; omega)]
  rfl

theorem actual_fetch {p : Placement} {s t : Machine} {base : Address} {site : Site}
    (entry : FrameEntry p s base) (frame : Frame p s t) (member : site ∈ sites)
    (pc : t.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)) :
    (LeanRV64D.Functions.fetch ()).run t = .ok site.encoding.fetchResult t := by
  let ip := base + BitVec.ofNat 64 site.offset
  obtain ⟨even, within⟩ := geometry member
  have baseValid := entry.callerValid
  change base.toNat + 142 ≤ 2^64 at baseValid
  have ipNat : ip.toNat = base.toNat + site.offset := by
    simp only [ip, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show site.offset < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2^64 by omega)]
  have baseAligned := entry.alignment
  have aligned : Sail.BitVec.access ip 0 = 0#1 :=
    halfword_aligned_of_toNat ip (by rw [ipNat]; omega)
  have loaded := caller_loaded entry frame
  have two : (fetch_bytes ip ip 2).run t = .ok (.FetchBytes_Success (half site.offset)) t := by
    rw [← half_loaded loaded _ (by omega)]
    exact fetch_bytes_from_RAM ip (entry.platform.fetch t frame.stable ip 2 (.inl rfl)
      (region_span entry.callerValid (by change site.offset + 2 ≤ 142; omega))).ordinary
  have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have high : (fetch_bytes ip (ip + 2#64) 2).run t = .ok (.FetchBytes_Success (half (site.offset + 2))) t := by
    rw [upper, ← half_loaded loaded _ (by omega)]
    exact fetch_bytes_from_RAM ip (entry.platform.fetch t frame.stable _ 2 (.inl rfl)
      (region_span entry.callerValid (by change site.offset + 2 + 2 ≤ 142; omega))).ordinary
  have four : (fetch_bytes ip ip 4).run t =
      .ok (.FetchBytes_Success (half (site.offset + 2) ++ half site.offset)) t := by
    have ram := fetch_bytes_from_RAM ip (entry.platform.fetch t frame.stable ip 4 (.inr rfl)
      (region_span entry.callerValid within)).ordinary
    rw [mappedBytes_four, half_loaded loaded _ (by omega)] at ram
    rwa [upper, half_loaded loaded _ (by omega)] at ram
  have ret := fetch_from_granules t ip (half site.offset) (half (site.offset+2)) pc aligned
    (entry.platform.profile t frame.stable).1 (fun _ => four) (fun _ => two) (fun _ _ => high)
  rwa [fetch_result member] at ret

end Discv5.Wakeup.RISCV64
