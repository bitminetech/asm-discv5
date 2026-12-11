import ImportedProofs.Discv5HashRISCV64.Image

namespace Discv5.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
attribute [local irreducible] fetch fetch_bytes mappedBytes


def Loaded (linked : LinkedImage) (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < (image linked).length, mapping.byteAt (base + BitVec.ofNat 64 i) = (image linked)[i]!

theorem geometry {linked : LinkedImage} {site : Site} (inside : site ∈ sites linked) :
    site.offset % 2 = 0 ∧ site.offset + 2 ≤ (image linked).length ∧ (site.offset % 4 = 0 ∨ site.encoding.width = 4 → site.offset + 4 ≤ 104) := by
  cases linked <;> simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  all_goals rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def fetchByte (linked : LinkedImage) (mapping : LinuxMapping) (base : Address) (i : Nat) : BitVec 8 :=
  if i < (image linked).length then (image linked)[i]! else mapping.byteAt (base + BitVec.ofNat 64 i)

def fetchHalf (linked : LinkedImage) (mapping : LinuxMapping) (base : Address) (i : Nat) : BitVec 16 :=
  fetchByte linked mapping base (i + 1) ++ fetchByte linked mapping base i

private theorem half_loaded {linked : LinkedImage} {mapping : LinuxMapping} {base : Address} (loaded : Loaded linked mapping base)
    (off : Nat) : mappedBytes mapping (base + BitVec.ofNat 64 off) 2 = fetchHalf linked mapping base off := by
  have byte (i : Nat) : mapping.byteAt (base + BitVec.ofNat 64 i) = fetchByte linked mapping base i := by
    by_cases fit : i < (image linked).length
    · exact (loaded i fit).trans (if_pos fit).symm
    · exact (if_neg fit).symm
  rw [mappedBytes_two, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [byte (off + 1), byte off]
  rfl

private theorem half_image {linked : LinkedImage} (mapping : LinuxMapping) (base : Address) (i : Nat)
    (bound : i + 2 ≤ (image linked).length) :
    fetchHalf linked mapping base i = (image linked)[i + 1]! ++ (image linked)[i]! := by
  simp only [fetchHalf, fetchByte, if_pos (show i + 1 < (image linked).length by omega),
    if_pos (show i < (image linked).length by omega)]

private theorem image_fetch_result {linked : LinkedImage} {site : Site} (inside : site ∈ sites linked) :
    let low := (image linked)[site.offset + 1]! ++ (image linked)[site.offset]!
    let high := (image linked)[site.offset + 3]! ++ (image linked)[site.offset + 2]!
    (if isRVC low then .F_RVC low else .F_Base (high ++ low)) = site.encoding.fetchResult ∧
      (isRVC low = false → site.offset + 4 ≤ (image linked).length) := by
  cases linked <;> simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  all_goals rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> first | rfl | decide +kernel

private theorem fetch_result {linked : LinkedImage} (mapping : LinuxMapping) (base : Address)
    {site : Site} (inside : site ∈ sites linked) :
    (if isRVC (fetchHalf linked mapping base site.offset) then .F_RVC (fetchHalf linked mapping base site.offset)
      else .F_Base (fetchHalf linked mapping base (site.offset + 2) ++ fetchHalf linked mapping base site.offset)) =
      site.encoding.fetchResult := by
  let low := (image linked)[site.offset + 1]! ++ (image linked)[site.offset]!
  let high := (image linked)[site.offset + 3]! ++ (image linked)[site.offset + 2]!
  have ⟨expected, upper⟩ := image_fetch_result inside
  change (if isRVC low then FetchResult.F_RVC low else FetchResult.F_Base (high ++ low)) = _ at expected
  change (isRVC low = false → site.offset + 4 ≤ (image linked).length) at upper
  rw [show fetchHalf linked mapping base site.offset = low from half_image mapping base _ (geometry inside).2.1]
  cases selected : isRVC low with
  | true => simpa only [selected, if_true] using expected
  | false =>
    have fits := upper selected
    have eq : fetchHalf linked mapping base (site.offset + 2) = high := by
      simpa only [high, Nat.add_assoc] using half_image mapping base (site.offset + 2) (by omega)
    rw [eq]
    simpa only [selected] using expected

theorem actual_fetch {linked : LinkedImage} {mapping : LinuxMapping}
    {s : Machine} {base : Address} {site : Site} (member : site ∈ sites linked)
    (loaded : Loaded linked mapping base)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (ipEven : Sail.BitVec.access (base + BitVec.ofNat 64 site.offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (ram : ∀ address width, address.toNat + width ≤ base.toNat + 104 →
      base.toNat ≤ address.toNat → OrdinaryRead mapping s address width (.InstructionFetch ()))
    (baseFits : base.toNat + 104 ≤ 2^64) (baseAligned : base.toNat % 4 = 0) :
    (fetch ()).run s = .ok site.encoding.fetchResult s := by
  let ip := base + BitVec.ofNat 64 site.offset
  obtain ⟨_, within2, within4⟩ := geometry member
  rw [byte_extents] at within2
  have ipNat : ip.toNat = base.toNat + site.offset := by
    simp only [ip, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show site.offset < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2^64 by omega)]
  have two : (fetch_bytes ip ip 2).run s =
      .ok (.FetchBytes_Success (fetchHalf linked mapping base site.offset)) s := by
    rw [← half_loaded loaded]
    exact fetch_bytes_from_RAM ip (ram ip 2 (by omega) (by omega))
  have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have upperNat : (ip + 2#64).toNat = base.toNat + site.offset + 2 := by
    rw [BitVec.toNat_add, ipNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have needsUpper (h : isRVC (fetchHalf linked mapping base site.offset) = false) : site.encoding.width = 4 := by
    have exactEnc := fetch_result mapping base member
    rw [h] at exactEnc
    cases e : site.encoding with
    | compressed half =>
      simp only [e, Encoding.fetchResult, Bool.false_eq_true, if_false] at exactEnc
      contradiction
    | base word => rfl
  have high (needs : isRVC (fetchHalf linked mapping base site.offset) = false) : (fetch_bytes ip (ip + 2#64) 2).run s =
      .ok (.FetchBytes_Success (fetchHalf linked mapping base (site.offset + 2))) s := by
    have grant := fetch_bytes_from_RAM ip (ram (ip + 2#64) 2 (by
      have := within4 (.inr (needsUpper needs)); omega) (by omega))
    rw [upper, half_loaded loaded] at grant
    rw [upper]
    exact grant
  have four (aligned : is_aligned_vaddr (.Virtaddr ip) 4 = true) : (fetch_bytes ip ip 4).run s =
      .ok (.FetchBytes_Success (fetchHalf linked mapping base (site.offset + 2) ++ fetchHalf linked mapping base site.offset)) s := by
    have a : ip.toNat % 4 = 0 := by
      rw [word_aligned_of_toNat] at aligned
      exact of_decide_eq_true aligned
    have o : site.offset % 4 = 0 := by omega
    have grant := fetch_bytes_from_RAM ip (ram ip 4 (by have := within4 (.inl o); omega) (by omega))
    rw [mappedBytes_four, half_loaded loaded] at grant
    rw [upper, half_loaded loaded] at grant
    exact grant
  have result := fetch_from_granules s ip (fetchHalf linked mapping base site.offset)
    (fetchHalf linked mapping base (site.offset + 2)) pc ipEven compressed four (fun _ => two) (fun _ needs => high needs)
  rw [fetch_result mapping base member] at result
  exact result

end Discv5.Hash.RISCV64
