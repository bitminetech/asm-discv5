import Models.Discv5ChallengeFindRISCV64Boundary
import Proofs.Discv5ChallengeFindRISCV64

namespace Discv5.ChallengeFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.Bucket.RISCV64 (Placement view storeSite loadSite)

def OwnsPhysical (place : Placement) (state : Machine) (physical : Address) : Prop :=
  ∃ addr, Written place state addr ∧ physical = place.physical addr

structure Frame (place : Placement) (initial current : Machine) : Prop where
  stable : Stable place initial current
  outside : ∀ physical, ¬ OwnsPhysical place initial physical →
    current.mem[physical.toNat]? = initial.mem[physical.toNat]?

theorem body_span {base : Address} {off width : Nat} (valid : (callerCode base).Valid) (bound : off + width ≤ 208) :
    Span (callerCode base) (base + BitVec.ofNat 64 off) width := by
  intro i hi
  change base.toNat + 208 ≤ 2^64 at valid
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Region.Contains, callerCode, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show off + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (off + i) < 2^64 by omega)]
  omega

theorem code_unchanged {place : Placement} {s t : Machine} {base : Address} (entry : Entry place s base)
    (frame : Frame place s t) {addr : Address} (inside : InputCode base addr) :
    (view place t).byteAt addr = (view place s).byteAt addr := by
  have untouched := frame.outside (place.physical addr) (fun ⟨loan, granted, eq⟩ =>
    match granted with
    | .inl stack => entry.platform.disjoint addr loan (.inl inside) stack eq
    | .inr ⟨i, hi, sent⟩ =>
      entry.platform.sentDataApart addr loan (.inl inside) i hi sent
        (fun same => entry.platform.sentCodeApart i hi loan sent (same ▸ inside)) eq)
  exact congrArg (fun o : Option (BitVec 8) => o.getD 0) untouched

theorem caller_loaded {place : Placement} {s t : Machine} {base : Address}
    (entry : Entry place s base) (frame : Frame place s t) : Loaded place t base := by
  intro i hi
  have own := body_span entry.callerValid (off := i) (width := 1) (by change i < 206 at hi; omega) 0 (by decide)
  have same := code_unchanged entry frame (.inl (by simpa using own))
  exact same.trans (entry.callerLoaded i hi)

theorem geometry {site : Site} (inside : site ∈ sites) :
    site.offset % 2 = 0 ∧ site.offset + 2 ≤ image.length ∧ (site.offset % 4 = 0 ∨ site.encoding.width = 4 → site.offset + 4 ≤ 208) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def fetchByte (mapping : LinuxMapping) (base : Address) (i : Nat) : BitVec 8 :=
  if i < image.length then image[i]!.toBitVec else mapping.byteAt (base + BitVec.ofNat 64 i)

def fetchHalf (mapping : LinuxMapping) (base : Address) (i : Nat) : BitVec 16 :=
  fetchByte mapping base (i + 1) ++ fetchByte mapping base i

private theorem half_loaded {place : Placement} {s : Machine} {base : Address} (loaded : Loaded place s base)
    (off : Nat) : mappedBytes (view place s) (base + BitVec.ofNat 64 off) 2 = fetchHalf (view place s) base off := by
  have byte (i : Nat) : (view place s).byteAt (base + BitVec.ofNat 64 i) = fetchByte (view place s) base i := by
    by_cases fit : i < image.length
    · exact (loaded i fit).trans (if_pos fit).symm
    · exact (if_neg fit).symm
  rw [mappedBytes_two, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [byte (off + 1), byte off]
  rfl

private theorem half_image (mapping : LinuxMapping) (base : Address) (i : Nat)
    (bound : i + 2 ≤ image.length) :
    fetchHalf mapping base i = image[i + 1]!.toBitVec ++ image[i]!.toBitVec := by
  simp only [fetchHalf, fetchByte, if_pos (show i + 1 < image.length by omega),
    if_pos (show i < image.length by omega)]

private theorem fetch_result (mapping : LinuxMapping) (base : Address) {site : Site} (inside : site ∈ sites) :
    (if isRVC (fetchHalf mapping base site.offset) then .F_RVC (fetchHalf mapping base site.offset)
      else .F_Base (fetchHalf mapping base (site.offset + 2) ++ fetchHalf mapping base site.offset)) =
      site.encoding.fetchResult := by
  rw [half_image mapping base _ (geometry inside).2.1]
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (rw [half_image mapping base _ (by decide +kernel)]; rfl)

theorem actual_fetch {place : Placement} {s t : Machine} {base : Address} {site : Site}
    (entry : Entry place s base) (frame : Frame place s t) (member : site ∈ sites)
    (pc : t.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)) :
    (LeanRV64D.Functions.fetch ()).run t = .ok site.encoding.fetchResult t := by
  let live := view place t
  let ip := base + BitVec.ofNat 64 site.offset
  obtain ⟨even, within2, within4⟩ := geometry member
  change site.offset + 2 ≤ 206 at within2
  have baseValid := entry.callerValid
  change base.toNat + 208 ≤ 2^64 at baseValid
  have ipNat : ip.toNat = base.toNat + site.offset := by
    simp only [ip, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show site.offset < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2^64 by omega)]
  have baseAligned := entry.alignment
  have ipEven : Sail.BitVec.access ip 0 = 0#1 :=
    halfword_aligned_of_toNat ip (by rw [ipNat]; omega)
  have loaded := caller_loaded entry frame
  have two : (fetch_bytes ip ip 2).run t =
      .ok (.FetchBytes_Success (fetchHalf live base site.offset)) t := by
    rw [← half_loaded loaded]
    exact fetch_bytes_from_RAM ip (entry.platform.fetchRam t frame.stable ip 2 (.inl rfl)
      (.inl (body_span entry.callerValid (by omega)))).ordinary
  have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have needsUpper (h : isRVC (fetchHalf live base site.offset) = false) : site.encoding.width = 4 := by
    have exactEnc := fetch_result live base member
    rw [h] at exactEnc
    cases e : site.encoding with
    | compressed half =>
      simp only [e, Encoding.fetchResult, Bool.false_eq_true, if_false] at exactEnc
      contradiction
    | base word => rfl
  have high (needs : isRVC (fetchHalf live base site.offset) = false) : (fetch_bytes ip (ip + 2#64) 2).run t =
      .ok (.FetchBytes_Success (fetchHalf live base (site.offset + 2))) t := by
    rw [upper, ← half_loaded loaded]
    exact fetch_bytes_from_RAM ip (entry.platform.fetchRam t frame.stable _ 2 (.inl rfl)
      (.inl (body_span entry.callerValid (by have := within4 (.inr (needsUpper needs)); omega)))).ordinary
  have four (aligned : is_aligned_vaddr (.Virtaddr ip) 4 = true) : (fetch_bytes ip ip 4).run t =
      .ok (.FetchBytes_Success (fetchHalf live base (site.offset + 2) ++ fetchHalf live base site.offset)) t := by
    have a : ip.toNat % 4 = 0 := by
      rw [word_aligned_of_toNat] at aligned
      exact of_decide_eq_true aligned
    have o : site.offset % 4 = 0 := by omega
    have ram := fetch_bytes_from_RAM ip (entry.platform.fetchRam t frame.stable ip 4 (.inr rfl)
      (.inl (body_span entry.callerValid (within4 (.inl o))))).ordinary
    rw [mappedBytes_four, half_loaded loaded] at ram
    rwa [upper, half_loaded loaded] at ram
  have result := fetch_from_granules t ip (fetchHalf live base site.offset) (fetchHalf live base (site.offset + 2))
    pc ipEven (entry.platform.profile t frame.stable).1 four (fun _ => two) (fun _ needs => high needs)
  rwa [fetch_result live base member] at result

end Discv5.ChallengeFind.RISCV64
