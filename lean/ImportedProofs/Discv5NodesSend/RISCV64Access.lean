import ImportedProofs.Discv5NodesSend.Permissions
import ImportedProofs.Discv5NodesSend.RISCV64Pub

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open SendMessage (Every Covers)

def localByte (l : Layout) (q : Address) :=
  (outer l).Contains q ∨ nested l q ∨ l.scratch.Contains q ∨ l.stateArea.Contains q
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
theorem authorize (o : Start p base l i r code initial) (k : SiteIndex) {e : Access}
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

theorem frame_access (o : Start p base l i r code initial) (off w : Nat) (fit : off+w ≤ 112) :
    Operand l (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.space.outer_valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 112; omega)

theorem cell_access (o : Start p base l i r code initial) {j : Nat} (fit : j < r.records.length) :
    Operand l (some (cell l.scratch.base (index r j),8)) := by
  intro k hk
  right; right; left
  change l.scratch.Contains (selectorAt l (r.start+j) + BitVec.ofNat 64 k)
  rw [selector_eq,BitVec.add_assoc,← BitVec.ofNat_add]
  have v := o.space.inner.valid
  have cap := o.source.range
  unfold Request.stop at cap
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ v.scratch.1 _ (by have := v.room; omega)

theorem owned {q : Address} (hit : localByte l q) : privateByte l q :=
  hit.elim Or.inl fun h => h.elim private_stack fun v =>
    v.elim private_scratch fun w => .inr (.inr (.inr (.inl w)))

end Discv5.NodesSend.RISCV64
