import ImportedProofs.Discv5SendWhoareyouRISCV64.SendActionScalar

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

open Discv5.Bucket.RISCV64 (pushState slotPC slotAddress push_sp)
private theorem word_event_aligned {base address : Address} {site : Site}
    (align : address.toNat % 8 = 0) :
    WordEventAligned (observe base site address) := by
  unfold WordEventAligned observe
  constructor
  · intro a n eq
    change (match site.scalar with
      | .LOAD (_, _, _, _, len) => some (address, len.toNat)
      | _ => none) = some (a, n) at eq
    split at eq
    · cases eq
      exact align
    · contradiction
  · intro a n eq
    change (match site.scalar with
      | .STORE (_, _, _, len) => some (address, len.toNat)
      | _ => none) = some (a, n) at eq
    split at eq
    · cases eq
      exact align
    · contradiction


private theorem push_aligned {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (n : Nat) (fit : n ≤ 13) :
    ∀ e ∈ pushTrace p s base n, WordEventAligned e := by
  induction n with
  | zero =>
    intro e hit
    rw [pushTrace, List.mem_singleton] at hit
    subst e
    exact word_event_aligned (site := siteAt 0) (base := base) (address := 0) (by decide)
  | succ n ih =>
    intro e hit
    have index : n + 1 < 49 := by omega
    rw [pushTrace, dif_pos index, List.mem_append, List.mem_singleton] at hit
    rcases hit with before | rfl
    · exact ih (by omega) e before
    · let j : SiteIndex := ⟨n+1, index⟩
      obtain ⟨_, _, op⟩ := spill_opcode n (by omega) j rfl
      have address : effectiveAddress (pushState p s base n) (siteAt j) = slotAddress s n := by
        unfold effectiveAddress
        rw [op]
        change ((pushState p s base n).regs.get? .x2).getD 0 +
          (BitVec.ofNat 12 (8*n)).signExtend 64 = _
        rw [push_sp]
        have imm : (BitVec.ofNat 12 (8*n)).signExtend 64 = BitVec.ofNat 64 (8*n) := by
          match n with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
          | _ + 13 => omega
        rw [imm]
        rfl
      change WordEventAligned (observed (pushState p s base n) (slotPC base n) (siteAt j))
      rw [observed, address]
      exact word_event_aligned (spill_slot entry n (by omega)).2

private theorem first_aligned {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : ∀ e ∈ firstTrace p s base, WordEventAligned e := by
  intro e h
  simp only [firstTrace, headerTrace, List.mem_append] at h
  rcases h with (push | head) | tail
  · exact push_aligned entry 13 (by decide) e push
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (unfold plain; exact word_event_aligned (by decide))
    all_goals unfold accessed
    · exact word_event_aligned (context_aligned entry)
    · exact word_event_aligned (count_aligned entry)
    · exact word_event_aligned entry.bufferAligned
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl <;> unfold plain <;> exact word_event_aligned (by decide)

private theorem return_aligned {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : ∀ e ∈ returnTrace s base, WordEventAligned e := by
  intro e h
  rw [returnTrace, List.mem_append] at h
  rcases h with restored | last
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp restored
    exact word_event_aligned (spill_slot entry i.val i.isLt).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
    rcases last with rfl | rfl <;> unfold plain <;> exact word_event_aligned (by decide)

theorem action_aligned {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) :
    ∀ e ∈ (canonicalTrace p s base).body, WordEventAligned e := by
  intro e h
  by_cases fits : size s ≤ available p s
  · simp only [canonicalTrace, if_pos fits, Transcript.body, List.mem_append] at h
    rcases h with (first | reserve) | (emit | last)
    · exact first_aligned entry e first
    · simp only [reserveTrace, List.mem_cons, List.not_mem_nil, or_false] at reserve
      rcases reserve with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | unfold plain; exact word_event_aligned (by decide)
                      | unfold accessed; exact word_event_aligned (count_aligned entry)
    · simp only [emitTrace, List.mem_cons, List.not_mem_nil, or_false] at emit
      rcases emit with rfl | rfl | rfl
      · unfold accessed
        exact word_event_aligned (output_align entry fits)
      · unfold accessed
        exact word_event_aligned (kind_aligned entry fits)
      · unfold plain
        exact word_event_aligned (by decide)
    · exact return_aligned entry e last
  · simp only [canonicalTrace, if_neg fits, Transcript.body, List.mem_append] at h
    exact h.elim (first_aligned entry e) (return_aligned entry e)

end Discv5.SendWhoareyou.RISCV64.NativeAction
