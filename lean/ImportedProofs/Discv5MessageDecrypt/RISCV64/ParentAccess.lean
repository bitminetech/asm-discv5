import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentPublic
import Proofs.Discv5CopyRISCV64Contract

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_inside)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite fetchGranules)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

abbrev BoundedAccess (scope : BorrowScope) (events : List Access) :=
  ∀ a ∈ events, CallAccess scope (memoryEvent a)

theorem borrow_append {P : BorrowScope} {a b : List Access}
    (left : BoundedAccess P a) (right : BoundedAccess P b) : BoundedAccess P (a ++ b) :=
  fun x h => (List.mem_append.mp h).elim (left x) (right x)

theorem borrow_read {P : BorrowScope} {a : Addr} {w : Width}
    (source : ∀ i < w.bytes, P.protected (a + BitVec.ofNat 64 i)) :
    CallAccess P (memoryEvent (.read a w)) :=
  ⟨fun _ ⟨i, h, eq⟩ => eq ▸ source i h, by simp [memoryEvent], by simp [memoryEvent], by simp [memoryEvent]⟩

theorem borrow_fetch {P : BorrowScope} {a : Addr} {w : Nat}
    (source : ∀ i < w, P.protected (a + BitVec.ofNat 64 i)) :
    CallAccess P (memoryEvent (.fetch a w)) :=
  ⟨fun _ ⟨i, h, eq⟩ => eq ▸ source i h, by simp [memoryEvent], by simp [memoryEvent], by simp [memoryEvent]⟩

theorem borrow_write {P : BorrowScope} {a : Addr} {w : Width}
    (dest : ∀ i < w.bytes, P.exclusive (a + BitVec.ofNat 64 i)) :
    CallAccess P (memoryEvent (.write a w)) :=
  ⟨by simp [memoryEvent], fun _ ⟨i, h, eq⟩ => eq ▸ dest i h, by simp [memoryEvent], by simp [memoryEvent]⟩

theorem fetch_extent (linked : LinkedImage) {site : Site} (inCode : site ∈ sites linked) :
    let address := wrappedAddress linked + BitVec.ofNat 64 site.offset
    (fetchGranules address site.encoding.width).all (fun a =>
      decide ((wrappedAddress linked).toNat ≤ a.span.1.toNat ∧
        a.span.1.toNat + a.span.2 ≤ (wrappedAddress linked).toNat + extent)) = true := by
  cases linked <;> simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inCode
  repeat' rcases inCode with rfl | inCode
  all_goals decide +kernel

theorem fetch_is_fetch {pc : Addr} {width : Nat} {a : Access} (h : a ∈ fetchGranules pc width) :
    ∃ addr n, a = .fetch addr n := by
  unfold fetchGranules at h
  split at h
  · simp at h; exact ⟨_, _, h⟩
  · split at h
    · simp at h; exact ⟨_, _, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      cases h with
      | inl same => exact ⟨_, _, same⟩
      | inr same => exact ⟨_, _, same⟩

theorem local_fetch_borrows {linked : LinkedImage} {s : CPU} {packet : ByteList} {capacity : Nat}
    {site : Site} (member : site ∈ sites linked) :
    BoundedAccess (parentScope linked s packet capacity)
      (fetchGranules (wrappedAddress linked + BitVec.ofNat 64 site.offset) site.encoding.width) := by
  intro a hit
  obtain ⟨addr,width,rfl⟩ := fetch_is_fetch hit
  have fit := of_decide_eq_true (List.all_eq_true.mp (fetch_extent linked member) _ hit)
  apply borrow_fetch
  intro i hi
  apply Or.inl
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inl
  have bound : (wrappedAddress linked).toNat + extent ≤ 2^64 := wrapper_fits linked
  change (wrappedAddress linked).toNat ≤ addr.toNat ∧ addr.toNat + width ≤ (wrappedAddress linked).toNat + extent at fit
  change (wrappedAddress linked).toNat ≤ (addr + BitVec.ofNat 64 i).toNat ∧
    (addr + BitVec.ofNat 64 i).toNat < (wrappedAddress linked).toNat + extent
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : addr.toNat + i < 2^64)]
  omega

theorem site_fetch_borrows {linked : LinkedImage} {s : CPU} {packet : ByteList} {capacity : Nat}
    {block : List Site} (within : ∀ site ∈ block, site ∈ sites linked) :
    BoundedAccess (parentScope linked s packet capacity) (siteFetches (wrappedAddress linked) block) := by
  intro a seen
  obtain ⟨site, hit, belongs⟩ := List.mem_flatMap.mp seen
  exact local_fetch_borrows (within site hit) _ belongs

theorem local_access_borrows {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {s : CPU} {packet : ByteList} {capacity : Nat}
    {x y : RegisterMachine} {peers : List (Option (PeerWrite layout ordinary))}
    {block : List Site} {a : List Access}
    (path : ScheduledLocal layout ordinary linked (wrappedAddress linked) x peers block a y)
    (data : BoundedAccess (parentScope linked s packet capacity) (a.filter isData)) :
    BoundedAccess (parentScope linked s packet capacity) a := by
  induction path with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | @cons before next final peer peers site tail rem cpu op _ atSite _ _ _ _ _ _ ih =>
    have fetch := local_fetch_borrows (s := s) (packet := packet) (capacity := capacity) atSite.member
    rw [← atSite.atPC] at fetch
    simp only [List.filter_append, fetch_not_data, accesses_data, List.nil_append] at data
    exact borrow_append (borrow_append fetch (fun a h => data a (List.mem_append.mpr (.inl h))))
      (ih (fun a h => data a (List.mem_append.mpr (.inr h))))

#print axioms local_access_borrows
end Discv5.MessageDecrypt.RISCV64
