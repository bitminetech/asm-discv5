import ImportedProofs.Discv5SendWhoareyouRISCV64.SendPeerStep

namespace Discv5.SendWhoareyou.RISCV64.NativeAction

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement Access observe view)
open Discv5.RISCV64.LinuxRAM
open Discv5.Action.RISCV64
open Discv5.SendPacket.RISCV64 (actionPC action_entry actionStart)
open Discv5.SetEndpoint.RISCV64 (decodeGPR)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite applyHistory applyPeer applyHistory_regs)

set_option maxRecDepth 17000
set_option maxHeartbeats 3800000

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
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (rw [half_image mapping base _ (by decide +kernel)]; rfl)

/-- Permission to fetch comes from SendPacket's enclosing code loan. This
    remains valid after peer writes outside that loan. -/
theorem fetch_action {place : Placement} {initial t : Machine} {root base : Address}
    {extent : Nat} {site : Site}
    (parent : Discv5.SendPacket.RISCV64.Entry place extent initial root)
    (address : base = actionPC root)
    (stable : Discv5.SendPacket.RISCV64.Stable place initial t)
    (loaded : Loaded place t base) (member : site ∈ sites)
    (pc : t.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)) :
    (LeanRV64D.Functions.fetch ()).run t = .ok site.encoding.fetchResult t := by
  have entry : Entry place extent (actionStart place initial root) base :=
    address.symm ▸ action_entry parent
  have read (a : Address) (n : Nat) (width : n = 2 ∨ n = 4)
      (span : Span (callerCode base) a n) :
      OrdinaryRead (view place t) t a n (.InstructionFetch ()) := by
    subst base
    exact (parent.platform.fetch t stable a n width (fun i hi => .inr (.inl (.inl (span i hi))))).ordinary
  let live := view place t
  let ip := base + BitVec.ofNat 64 site.offset
  obtain ⟨even, within2, within4⟩ := geometry member
  have baseValid := entry.callerValid
  change base.toNat + 120 ≤ 2^64 at baseValid
  have ipNat : ip.toNat = base.toNat + site.offset := by
    simp only [ip, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show site.offset < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2^64 by omega)]
  have baseAligned := entry.alignment
  have ipEven : Sail.BitVec.access ip 0 = 0#1 :=
    halfword_aligned_of_toNat ip (by rw [ipNat]; omega)
  have two : (fetch_bytes ip ip 2).run t =
      .ok (.FetchBytes_Success (fetchHalf live base site.offset)) t := by
    rw [← half_loaded loaded]
    exact fetch_bytes_from_RAM ip (read ip 2 (.inl rfl)
      (body_span entry.callerValid (by omega)))
  have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have high : (fetch_bytes ip (ip + 2#64) 2).run t =
      .ok (.FetchBytes_Success (fetchHalf live base (site.offset + 2))) t := by
    rw [upper, ← half_loaded loaded]
    exact fetch_bytes_from_RAM ip (read _ 2 (.inl rfl)
      (body_span entry.callerValid (by omega)))
  have four : (fetch_bytes ip ip 4).run t =
      .ok (.FetchBytes_Success (fetchHalf live base (site.offset + 2) ++ fetchHalf live base site.offset)) t := by
    have ram := fetch_bytes_from_RAM ip (read ip 4 (.inr rfl)
      (body_span entry.callerValid within4))
    rw [mappedBytes_four, half_loaded loaded] at ram
    rwa [upper, half_loaded loaded] at ram
  have result := fetch_from_granules t ip (fetchHalf live base site.offset) (fetchHalf live base (site.offset + 2))
    pc ipEven (parent.platform.profile t stable.1).1 (fun _ => four) (fun _ => two) (fun _ _ => high)
  rwa [fetch_result live base member] at result


theorem loaded_from_queue {p : Placement} {initial s : Machine} {root : Address} {actual : Nat}
    (parent : Discv5.SendPacket.RISCV64.Entry p actual initial root)
    (frame : Discv5.SendPacket.RISCV64.Frame p initial s) :
    Loaded p s (actionPC root) := by
  intro i hi
  have own := body_span parent.actionValid (off := i) (width := 1)
    (by change i < 118 at hi; omega) 0 (by decide)
  exact (Discv5.SendPacket.RISCV64.read_unchanged parent frame
    (.inl (.inr (.inl (.inl (by simpa using own)))))).trans (parent.actionLoaded i hi)

theorem loaded_after_peer {p : Placement} {s : Machine} {base peer : Address}
    (valid : (callerCode base).Valid) (loaded : Loaded p s base)
    (outside : ∀ a, (callerCode base).Contains a → p.physical a ≠ peer) (byte : BitVec 8) :
    Loaded p (patchRAM s peer byte) base := by
  intro i hi
  have own := body_span valid (off := i) (width := 1)
    (by change i < 118 at hi; omega) 0 (by decide)
  exact (byte_outside (outside _ (by simpa using own))).trans (loaded i hi)

end Discv5.SendWhoareyou.RISCV64.NativeAction
