import ImportedProofs.Discv5SendWhoareyouRISCV64.SendPeerSchedule
import Proofs.Discv5SendPacketRISCV64Run

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement Access observe)
open Discv5.SendPacket.RISCV64
open Discv5.SetEndpoint.RISCV64 (decodeGPR)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def WordEventAligned (event : Access) : Prop :=
  (∀ a n, event.read = some (a, n) → a.toNat % 8 = 0) ∧
  (∀ a n, event.write = some (a, n) → a.toNat % 8 = 0)

private theorem word_event_aligned {base address : Address} {site : Fin 50}
    (align : address.toNat % 8 = 0) :
    WordEventAligned (event base site address) := by
  unfold event WordEventAligned observe
  constructor
  · intro a n eq
    change (match (siteAt site).scalar with
      | .LOAD (_, _, _, _, len) => some (address, len.toNat)
      | _ => none) = some (a, n) at eq
    split at eq
    · cases eq
      exact align
    · contradiction
  · intro a n eq
    change (match (siteAt site).scalar with
      | .STORE (_, _, _, len) => some (address, len.toNat)
      | _ => none) = some (a, n) at eq
    split at eq
    · cases eq
      exact align
    · contradiction

private theorem list_aligned_append {head tail : List Access}
    (left : ∀ e ∈ head, WordEventAligned e) (right : ∀ e ∈ tail, WordEventAligned e) :
    ∀ e ∈ head ++ tail, WordEventAligned e :=
  fun e h => (List.mem_append.mp h).elim (left e) (right e)

private theorem spills_aligned {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (n : Nat) (fit : n ≤ 13) :
    ∀ e ∈ spillsTrace s base n fit, WordEventAligned e := by
  induction n with
  | zero =>
    intro e hit
    simp only [spillsTrace, List.mem_singleton] at hit
    subst e
    exact word_event_aligned (by decide)
  | succ n ih =>
    rw [spillsTrace]
    apply list_aligned_append (ih (by omega))
    intro e hit
    simp only [List.mem_singleton] at hit
    subst e
    exact word_event_aligned (spill_slot entry n (by omega)).2

private theorem restores_aligned {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (n : Nat) (fit : n ≤ 13) :
    ∀ e ∈ restoreTrace s base n fit, WordEventAligned e := by
  induction n with
  | zero => simp [restoreTrace]
  | succ n ih =>
    rw [restoreTrace]
    apply list_aligned_append (ih (by omega))
    intro e hit
    simp only [List.mem_singleton] at hit
    subst e
    exact word_event_aligned (spill_slot entry n (by omega)).2

theorem queue_body_words_aligned {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    {trace : Transcript} (entry : Entry p actual s base) (shape : TraceShape p s base trace) :
    ∀ e ∈ trace.body, WordEventAligned e := by
  have zero : (0 : Address).toNat % 8 = 0 := by decide
  intro e hit
  simp only [Transcript.body, shape.start, shape.finish, enterActionTrace, prepareTrace,
    returnTrace, List.mem_append] at hit
  rcases hit with ((((save | prep) | call) | mid) | packet) | (rest | ret)
  · exact spills_aligned entry _ _ _ save
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at prep
    repeat' rcases prep with rfl | prep
    · exact word_event_aligned (site := 14) zero
    · exact word_event_aligned (site := 15) zero
    · exact word_event_aligned (site := 16) zero
    · exact word_event_aligned (site := 17) zero
    · exact word_event_aligned (site := 18) zero
    · exact word_event_aligned (site := 19) (cache_aligned entry)
    · exact word_event_aligned (site := 20) zero
    · exact word_event_aligned (site := 21) zero
    · exact word_event_aligned (site := 22) zero
  · simp only [List.mem_singleton] at call
    subst e
    exact word_event_aligned (by decide)
  · by_cases fit : Fits p s
    · have tail := shape.tail
      rw [if_pos fit] at tail
      rw [tail.1, endpointTrace] at mid
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mid
      repeat' rcases mid with rfl | mid
      all_goals exact word_event_aligned (by decide)
    · have tail := shape.tail
      rw [if_neg fit] at tail
      rw [tail.1, List.mem_singleton] at mid
      subst e
      exact word_event_aligned (by decide)
  · by_cases fit : Fits p s
    · have tail := shape.tail
      rw [if_pos fit] at tail
      rw [tail.2.1, packetTrace] at packet
      simp only [List.mem_cons, List.not_mem_nil, or_false] at packet
      repeat' rcases packet with rfl | packet
      · exact word_event_aligned (site := 30) (length_slot entry fit).2
      · exact word_event_aligned (site := 31) zero
      · exact word_event_aligned (site := 32) zero
      · exact word_event_aligned (site := 33) zero
      · exact word_event_aligned (site := 34) zero
    · have tail := shape.tail
      rw [if_neg fit] at tail
      rw [tail.2.1] at packet
      cases packet
  · exact restores_aligned entry _ _ _ rest
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ret
    rcases ret with rfl | rfl
    all_goals exact word_event_aligned (by decide)

theorem queue_word_registers_from_trace {s : Machine} {site : Site} {pc : Address}
    (inside : site ∈ sites) (present : ∀ src, ∃ value, decodeGPR s src = some value)
    (aligned : WordEventAligned (observed s pc site)) : QueueWordRegisters s site := by
  have load (imm : BitVec 12) (src dst : regidx)
      (opcode : site.scalar = .LOAD (imm, src, dst, false, 8)) :
      (effectiveAddress s site).toNat % 8 = 0 := by
    apply aligned.1 _ 8
    simp only [observed, observe, opcode]
    rfl
  have store (imm : BitVec 12) (src dst : regidx)
      (opcode : site.scalar = .STORE (imm, src, dst, 8)) :
      (effectiveAddress s site).toNat % 8 = 0 := by
    apply aligned.2 _ 8
    simp only [observed, observe, opcode]
    rfl
  have loadShape (imm : BitVec 12) (src dst : regidx)
      (eq : site.scalar = .LOAD (imm, src, dst, false, 8)) :
      src = .Regidx 2 ∨ src = .Regidx 18 := by
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
    repeat' rcases inside with rfl | inside
    all_goals first
    | cases eq
      first | exact .inl rfl | exact .inr rfl
    | contradiction
  have storeShape (imm : BitVec 12) (src dst : regidx)
      (eq : site.scalar = .STORE (imm, src, dst, 8)) :
      dst = .Regidx 2 ∨ dst = .Regidx 20 := by
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
    repeat' rcases inside with rfl | inside
    all_goals first
    | cases eq
      first | exact .inl rfl | exact .inr rfl
    | contradiction
  refine ⟨?_, ?_⟩
  · intro imm src dst opcode
    obtain ⟨origin, known⟩ := present src
    have addr : effectiveAddress s site = origin + imm.signExtend 64 := by
      rcases loadShape _ _ _ opcode with rfl | rfl
      · have gpr : s.regs.get? .x2 = some origin := known
        simp [effectiveAddress, opcode, gpr]
      · have gpr : s.regs.get? .x18 = some origin := known
        simp [effectiveAddress, opcode, gpr]
    exact ⟨origin, known, addr, addr ▸ load _ _ _ opcode⟩
  · intro imm src dst opcode
    obtain ⟨origin, target⟩ := present dst
    obtain ⟨value, source⟩ := present src
    have addr : effectiveAddress s site = origin + imm.signExtend 64 := by
      rcases storeShape _ _ _ opcode with rfl | rfl
      · have gpr : s.regs.get? .x2 = some origin := target
        simp [effectiveAddress, opcode, gpr]
      · have gpr : s.regs.get? .x20 = some origin := target
        simp [effectiveAddress, opcode, gpr]
    exact ⟨origin, value, source, target, addr, addr ▸ store _ _ _ opcode⟩

end Discv5.SendWhoareyou.RISCV64
