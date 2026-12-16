import ImportedProofs.Discv5OnPing.Permissions
import ImportedProofs.Discv5OnPing.RISCV64Bound

noncomputable section

namespace Discv5.OnPing.RISCV64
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
private def codeEncoding : Discv5.LogDistance.RISCV64.Encoding → Discv5.LoadBE.RISCV64.Encoding
  | .compressed h => .compressed h
  | .base w => .base w

private def codeSite (site : Site) : Discv5.LoadBE.RISCV64.Site :=
  ⟨site.offset, codeEncoding site.encoding, site.instr, site.scalar⟩

private instance siteDecision (i : SiteIndex) :
    Decidable (ValidSite linkedBytes 140 (codeSite (siteAt i))) := by
  unfold ValidSite
  cases (codeSite (siteAt i)).encoding <;> infer_instance

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
private theorem codeGeometry (i : SiteIndex) : ValidSite linkedBytes 140 (codeSite (siteAt i)) :=
  (by decide +kernel : ∀ j : SiteIndex, ValidSite linkedBytes 140 (codeSite (siteAt j))) i

theorem authorize (o : Start p base l i r code initial) (k : SiteIndex) {e : Access}
    (fetch : e.granules = granulesAt (sitePC base k) (siteAt k).encoding)
    (reads : Operand l e.read) (writes : Operand l e.write) : Authorized l (callerCode base).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro g member n fit
  rw [fetch] at member
  have same : Discv5.LoadBE.RISCV64.granulesAt (sitePC base k) (codeSite (siteAt k)).encoding =
      granulesAt (sitePC base k) (siteAt k).encoding := by
    cases enc : (siteAt k).encoding <;> simp [codeSite,codeEncoding,enc,
      Discv5.LoadBE.RISCV64.granulesAt,granulesAt]
  rw [← same] at member
  exact (covered_granules o.entry.callerValid o.entry.alignment (codeGeometry k) member n fit)

theorem frame_access (o : Start p base l i r code initial) (off w : Nat) (fit : off+w ≤ 112) :
    Operand l (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.space.outer_valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 112; omega)

theorem work_access (o : Start p base l i r code initial) (off : Nat) (fit : off+8 ≤ 64) :
    Operand l (some (l.scratch.base+BitVec.ofNat 64 off,8)) := by
  intro j hj
  right; right; left
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have v := o.space.inner.valid
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ v.scratch.1 _ (by have := v.room; omega)

theorem state_access (o : Start p base l i r code initial) :
    Operand l (some (l.state+104#64,8)) := by
  intro j hj
  right; right; right
  change l.stateArea.Contains (l.stateArea.base + BitVec.ofNat 64 104 + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ o.space.inner.valid.state.1 _
    (by change 104+j < 245392; omega)

theorem sender_access (o : Start p base l i r code initial) (off : Nat) (fit : off ≤ 8) :
    Operand l (some (sender l+BitVec.ofNat 64 off,8)) := by
  change Operand l (some (l.scratch.base+BitVec.ofNat 64 32+BitVec.ofNat 64 off,8))
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact work_access o _ (by omega)

theorem owned {q : Address} (hit : localByte l q) : privateByte l q :=
  hit.elim Or.inl fun h => h.elim private_stack fun v =>
    v.elim private_scratch fun w => .inr (.inr (.inr (.inl w)))

end Discv5.OnPing.RISCV64
