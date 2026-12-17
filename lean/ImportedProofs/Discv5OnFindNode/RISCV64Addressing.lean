import ImportedProofs.Discv5OnFindNode.RISCV64Ranges
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

open SendMessage (Every Covers Within offset_within)

theorem mem_byte {r : Crypto.Baseline.Region} (valid : r.Valid) {j : Nat} (lt : j < r.bytes) :
    r.Contains (r.base+BitVec.ofNat 64 j) :=
  Crypto.ARM64.Imported.caller_region_contains_offset _ valid _ lt


def localByte (l : Layout) (q : Address) :=
  (own l).Contains q ∨ (NodesPack.outer l).Contains q ∨ l.scratch.Contains q ∨ l.stateArea.Contains q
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
  fun _ fit => .inr (.inr (.inl (area.2 _ (mem_byte area.1 fit))))

theorem work_access (o : Start p base l i d code initial) :
    Operand l (some (l.scratch.base+8#64,8)) :=
  scratch_access (offset_within (off := 8) o.before.valid.scratch.1
    (by have := o.before.valid.room; omega) (by decide))

theorem header_access (o : Start p base l i d code initial) :
    Operand l (some (header l+8#64,8)) := by
  have sub := header_in o.before.valid
  exact scratch_access ((offset_within (off := 8) (n := 8) sub.1 (by exact of_decide_eq_true rfl) (by decide)).trans sub)

theorem span_access (o : Start p base l i d code initial) (fit : j < (shape i.query).records) :
    Operand l (some (location l i.query j+24#64,8)) := by
  have area := o.before.decoded.records_in o.before.valid
  have sub := (descriptor_in j fit area.1).trans area
  exact scratch_access ((offset_within (off := 24) (n := 8) sub.1 (by exact of_decide_eq_true rfl) (by decide)).trans sub)

theorem kind_access (o : Start p base l i d code initial) (present : field l i.query ≠ 0#64) :
    Operand l (some (field l i.query,8)) := by
  have sub := o.before.decoded.field_in o.before.valid present
  have area := (offset_within (off := 0) (n := 8) sub.1 (by exact of_decide_eq_true rfl) (by decide)).trans sub
  have use := scratch_access area
  change Operand l (some (field l i.query+0#64,8)) at use
  rwa [BitVec.add_zero] at use

theorem list_access (o : Start p base l i d code initial) (present : ∃ xs, operands i.query = some xs) :
    Operand l (some (field l i.query+24#64,8)) := by
  obtain ⟨xs,ok⟩ := present
  have hit := operands_iff.mp ok
  have fit := first_bounds hit
  change first i.query + (1 + childrenRecords xs) ≤ _ at fit
  rw [field_hit l hit]
  exact span_access o (j := first i.query) (by omega)

theorem peer_access (o : Start p base l i d code initial) (fit : j < 442) (off : Nat) (ok : off+1 ≤ 448) :
    Operand l (some (memberAt l j+BitVec.ofNat 64 off,1)) := by
  rw [member_eq]
  intro k hk
  right; right; right
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have area := node_in o.before.valid fit
  exact area.2 _ (mem_byte area.1 (by change off+k < 448; omega))

end Discv5.OnFindNode.RISCV64
