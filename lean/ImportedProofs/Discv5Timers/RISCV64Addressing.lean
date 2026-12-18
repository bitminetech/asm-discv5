import ImportedProofs.Discv5Timers.Range
import ImportedProofs.Discv5Timers.RISCV64Rules

noncomputable section
namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch.RISCV64 (Known)
open Discv5.Bucket.RISCV64 (pushState savedGpr)

variable {p : Placement} {base : Word} {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : Machine}
variable {op : Op} {j : Nat} {c : Driver p base l i b allocated code initial}

open Discv5.Bucket.RISCV64 (stack Frame)
open RequestDispatch.RISCV64 (Linear)

open SendMessage (Every Covers)

variable {q : Word}

def localByte (l : Layout) (q : Address) :=
  (own l).Contains q ∨ (LookupStart.own l).Contains q ∨ l.scratch.Contains q ∨ l.stateArea.Contains q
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
theorem authorize (o : Start p base l i b allocated code initial) (k : SiteIndex) {e : Access}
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

theorem frame_access (o : Start p base l i b allocated code initial) (off w : Nat) (fit : off+w ≤ 112) :
    Operand l (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.envelope.valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 112; omega)

theorem work_access (o : Start p base l i b allocated code initial) (off : Nat) (fit : off+8 ≤ 32) :
    Operand l (some (l.scratch.base+BitVec.ofNat 64 off,8)) := by
  intro k hk
  right; right; left
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  obtain ⟨_,data⟩ := o.context
  have room := data.space.valid.room
  exact mem_byte data.space.valid.scratch.1 (by omega)

theorem state_access {size : Nat} (area : Cell l q size) :
    Operand l (some (q,size)) :=
  fun _ fit => .inr (.inr (.inr (area.2 _ (mem_byte area.1 fit))))

theorem deadline_access (o : Start p base l i b allocated code initial) (off : Nat) (fit : off + 8 ≤ 245392) :
    Operand l (some (l.state + BitVec.ofNat 64 off,8)) := by
  obtain ⟨_,data⟩ := o.context
  exact state_access (cell data.space.valid off 8 fit (by decide))

theorem request_access (o : Start p base l i b allocated code initial) (lt : j < 32) (off size : Nat)
    (fit : off + size ≤ 152) (pos : 0 < size) :
    Operand l (some (request l j + BitVec.ofNat 64 off,size)) := by
  obtain ⟨_,data⟩ := o.context
  exact state_access (request_cell data.space.valid lt off size fit pos)

theorem node_access (o : Start p base l i b allocated code initial) (lt : j < NodeFind.slotCount) (off size : Nat)
    (fit : off + size ≤ 448) (pos : 0 < size) :
    Operand l (some (node l j + BitVec.ofNat 64 off,size)) := by
  obtain ⟨_,data⟩ := o.context
  exact state_access (node_cell data.space.valid lt off size fit pos)

end Discv5.Timers.RISCV64
