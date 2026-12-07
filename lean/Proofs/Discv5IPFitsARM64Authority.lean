import Proofs.Discv5IPFitsARM64Loans

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read_from_byte_grants)
open Discv5.Copy.ARM64 (writeBytes_allPerm)

theorem span_subregion {small outer : Region} {off : Nat}
    (outerValid : outer.Valid) (offset : small.base = outer.base + BitVec.ofNat 64 off)
    (fits : off + small.size ≤ outer.size) :
    ∀ a, small.Contains a → outer.Contains a := by
  intro a inside
  obtain ⟨lo, hi⟩ := inside
  have bound := outerValid
  change outer.base.toNat + outer.size ≤ 2^64 at bound
  have offValid : off < 2^64 := by omega
  have diff : small.base.toNat = outer.base.toNat + off := by
    have positive : 0 < small.size := by omega
    rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offValid,
      Nat.mod_eq_of_lt (by omega)]
  change outer.base.toNat ≤ a.toNat ∧ a.toNat < outer.base.toNat + outer.size
  omega

theorem TraceGranted.append {s : State} {head tail : List Access}
    (a : TraceGranted s head) (b : TraceGranted s tail) : TraceGranted s (head ++ tail) := by
  intro event seen
  exact (List.mem_append.mp seen).elim (a event) (b event)

theorem TraceGranted.one {s : State} {event : Access} (grant : Granted s event) :
    TraceGranted s [event] := by
  intro access seen
  obtain rfl := List.mem_singleton.mp seen
  exact grant

theorem span_offset {region : Region} (valid : region.Valid) {off width : Nat}
    (fits : off + width ≤ region.size) : Span region (region.base + BitVec.ofNat 64 off) width := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in valid (by omega)

theorem code_caller {s : State} (entry : Entry s) (i : Site) : CodeGrant s (sitePC s.pc i) := by
  refine ⟨(entry.callerImage i).2.1, Or.inl (span_offset entry.callerValid ?_)⟩
  change 4 * i.val + 4 ≤ 292
  have bound := i.isLt
  omega

theorem read_bytes {s : State} {region : Region}
    (grant : ∀ i < region.size, s.mem.canRead (region.base + BitVec.ofNat 64 i) 1 = true)
    {off width : Nat} (fits : off + width ≤ region.size) :
    s.mem.canRead (region.base + BitVec.ofNat 64 off) width = true := by
  apply read_from_byte_grants
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grant (off + i) (by omega)

theorem grant_context {s : State} (entry : Entry s) : ReadGrant s (context s) 8 := by
  exact ⟨entry.contextRead, Or.inl (fun i hi => offset_in (loan_valid entry).1 hi)⟩

theorem grant_candidate {s : State} (entry : Entry s) {off width : Nat}
    (fits : off + width ≤ 24) : ReadGrant s ((candidateLoan s).base + BitVec.ofNat 64 off) width :=
  ⟨read_bytes entry.candidateRead fits, Or.inr (Or.inl (span_offset (loan_valid entry).2.1 fits))⟩

theorem grant_policy {s : State} (entry : Entry s) {off width : Nat}
    (fits : off + width ≤ 40) : ReadGrant s ((policyLoan s).base + BitVec.ofNat 64 off) width :=
  ⟨read_bytes entry.policyRead fits, Or.inr (Or.inr (Or.inl (span_offset (loan_valid entry).2.2.1 fits)))⟩

theorem grant_policy_shift {s : State} (entry : Entry s) {off width : Nat}
    (fits : off + width ≤ 40) :
    ReadGrant s (stateBase s + (0x808#64 + BitVec.ofNat 64 off)) width := by
  rw [← BitVec.add_assoc]
  exact grant_policy entry fits

theorem grant_slot {s : State} (entry : Entry s) {i off width : Nat}
    (listed : i < slots) (fits : off + width ≤ stride) :
    ReadGrant s (slotBase s i + BitVec.ofNat 64 off) width := by
  rw [slot_address_add]
  exact ⟨read_bytes entry.tableRead (slot_offset_fits listed fits),
    Or.inr (Or.inr (Or.inr (Or.inl (span_offset (loan_valid entry).2.2.2 (slot_offset_fits listed fits)))))⟩

theorem grant_stack_read {s : State} (entry : Entry s) {off width : Nat}
    (fits : off + width ≤ 96) : ReadGrant s ((stack s).base + BitVec.ofNat 64 off) width :=
  ⟨read_bytes entry.stackRead fits,
    Or.inr (Or.inr (Or.inr (Or.inr (span_offset (stack_valid entry) fits))))⟩

theorem grant_stack_write {s : State} (entry : Entry s) {off width : Nat}
    (fits : off + width ≤ 96) : WriteGrant s ((stack s).base + BitVec.ofNat 64 off) width := by
  refine ⟨?_, span_offset (stack_valid entry) fits⟩
  have permitted := stack_grant entry [] off width fits
  unfold Memory.canWrite at permitted ⊢
  rw [writeBytes_allPerm] at permitted
  exact permitted

theorem plain_granted {s : State} (entry : Entry s) (i : Site) : Granted s ⟨sitePC s.pc i, none, none⟩ :=
  ⟨code_caller entry i, by simp, by simp⟩

theorem TraceGranted.plain {s : State} (entry : Entry s) (i : Site) :
    TraceGranted s [⟨sitePC s.pc i, none, none⟩] :=
  .one (plain_granted entry i)

theorem caller_read_granted {s : State} (entry : Entry s) (i : Site) {address : Address} {width : Nat}
    (read : ReadGrant s address width) : Granted s ⟨sitePC s.pc i, some (address, width), none⟩ := by
  refine ⟨code_caller entry i, ?_, by simp⟩
  intro p n found
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
  exact read

theorem caller_write_granted {s : State} (entry : Entry s) (i : Site) {address : Address} {width : Nat}
    (write : WriteGrant s address width) : Granted s ⟨sitePC s.pc i, none, some (address, width)⟩ := by
  refine ⟨code_caller entry i, by simp, ?_⟩
  intro p n found
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
  exact write

end Discv5.IPFits.ARM64
