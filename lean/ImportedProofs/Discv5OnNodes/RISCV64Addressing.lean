import ImportedProofs.Discv5OnNodes.RISCV64Ranges

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

open Discv5.RISCV64.LinkedFetch
open SendMessage (Every Covers Within offset_within)

theorem mem_byte {r : Crypto.Baseline.Region} (valid : r.Valid) {j : Nat} (lt : j < r.bytes) :
    r.Contains (r.base+BitVec.ofNat 64 j) :=
  Crypto.ARM64.Imported.caller_region_contains_offset _ valid _ lt


def localByte (l : Layout) (q : Address) :=
  (own l).Contains q ∨ (outer l).Contains q ∨ Reply.Data l q
def Operand (l : Layout) : Option (Address × Nat) → Prop
  | none => True
  | some (q,n) => ∀ j < n, localByte l (q + BitVec.ofNat 64 j)

theorem Operand.inside {op} (h : Operand l op) : Covers (localByte l) op := by
  intro q n eq
  rw [eq] at h
  exact h

structure Authorized (l : Layout) (code : Address → Prop) (e : Access) : Prop where
  fetch : ∀ g ∈ e.granules, ∀ n < g.2, code (g.1 + BitVec.ofNat 64 n)
  read : Operand l e.read
  write : Operand l e.write

open Discv5.LogDistance.RISCV64 (Site granulesAt)
theorem authorize (o : Start p base l i d code initial) (k : SiteIndex) {e : Access}
    (fetch : e.granules = granulesAt (sitePC base k) (siteAt k).encoding)
    (reads : Operand l e.read) (writes : Operand l e.write) : Authorized l (callerCode base).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro g member n fit
  rw [fetch] at member
  have same : Discv5.LoadBE.RISCV64.granulesAt (sitePC base k) (sharedSite (siteAt k)).encoding =
      granulesAt (sitePC base k) (siteAt k).encoding := by
    cases enc : (siteAt k).encoding <;> simp [sharedSite,sharedEncoding,enc,
      Discv5.LoadBE.RISCV64.granulesAt,granulesAt]
  rw [← same] at member
  exact (covered_granules o.entry.callerValid o.entry.alignment (site_geometry k) member n fit)

theorem frame_access (o : Start p base l i d code initial) (off w : Nat) (fit : off+w ≤ 112) :
    Operand l (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.envelope.valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 112; omega)

theorem scratch_access {size : Nat}
    (area : Within ⟨q,size⟩ l.scratch) : Operand l (some (q,size)) :=
  fun _ fit => .inr (.inr (.inr (.inl (area.2 _ (mem_byte area.1 fit)))))

theorem size_access (o : Start p base l i d code initial) :
    Operand l (some (l.scratch.base+72#64,8)) :=
  scratch_access (offset_within (off := 72) o.before.valid.scratch.1
    (by have := o.before.valid.room; omega) (by decide))

theorem descriptor_access (o : Start p base l i d code initial) (present : field l i.query 2 ≠ 0#64)
    (off : Nat) (ok : off+8 ≤ 32) :
    Operand l (some (field l i.query 2+BitVec.ofNat 64 off,8)) := by
  have sub := o.before.decoded.field_in (r := 2) o.before.valid present
  exact scratch_access ((offset_within (off := off) (n := 8) sub.1 ok (by decide)).trans sub)

theorem kind_access (o : Start p base l i d code initial) (present : field l i.query 2 ≠ 0#64) :
    Operand l (some (field l i.query 2,8)) := by
  have use := descriptor_access o present 0 (by decide)
  change Operand l (some (field l i.query 2+0#64,8)) at use
  rwa [BitVec.add_zero] at use

theorem request_access (o : Start p base l i d code initial) (fit : indexOf i < 32)
    (off w : Nat) (ok : off+w ≤ 152) (pos : 0 < w) :
    Operand l (some (requestPtr l i+BitVec.ofNat 64 off,w)) := by
  have sub := record_inside o.before.valid fit
  have area := (offset_within (off := off) (n := w) sub.1 ok pos).trans sub
  exact fun _ lt => .inr (.inr (.inl (area.2 _ (mem_byte area.1 lt))))

theorem flag_access (o : Start p base l i d code initial) :
    Operand l (some ((LookupAdvance.lookupArea l (rowIndex i)).base+32#64,8)) := by
  have sub := LookupAdvance.lookup_inside o.before.valid (rowIndex i)
  have area := (offset_within (off := 32) (n := 8) sub.1 (by change 32+8 ≤ 1848; decide) (by decide)).trans sub
  exact fun _ lt => .inr (.inr (.inl (area.2 _ (mem_byte area.1 lt))))

theorem meta_access (o : Start p base l i d code initial) (off : Nat) (ok : off+8 ≤ 80) :
    Operand l (some (l.scratch.base+BitVec.ofNat 64 off,8)) :=
  scratch_access (offset_within (off := off) o.before.valid.scratch.1
    (by have := o.before.valid.room; omega) (by decide))

theorem header_access (o : Start p base l i d code initial) :
    Operand l (some (OnPong.header l+8#64,8)) := by
  have sub := header_in o.before.valid
  exact scratch_access ((offset_within (off := 8) (n := 8) sub.1 (by exact of_decide_eq_true rfl) (by decide)).trans sub)

theorem span_access (o : Start p base l i d code initial) (fit : j < (shape i.query).records) :
    Operand l (some (OnPong.location l i.query j+24#64,8)) := by
  have table := o.before.decoded.records_in o.before.valid
  have sub := (OnPong.descriptor_in j fit table.1).trans table
  exact scratch_access ((offset_within (off := 24) (n := 8) sub.1 (by change 24+8 ≤ 32; decide) (by decide)).trans sub)

end Discv5.OnNodes.RISCV64
