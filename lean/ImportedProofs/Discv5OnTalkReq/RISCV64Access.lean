import ImportedProofs.Discv5OnTalkReq.RISCV64Pub

noncomputable section

namespace Discv5.OnTalkReq.RISCV64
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

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open SendMessage (Every Covers)

def localByte (l : Layout) (id : Id) (q : Address) :=
  (outer l).Contains q ∨ nested l q ∨ q = (OnTalkReq.destination l id)
def Operand (l : Layout) (id : Id) : Option (Address × Nat) → Prop
  | none => True
  | some (q,n) => ∀ j < n, localByte l id (q + BitVec.ofNat 64 j)

theorem Operand.inside {op} (h : Operand l id op) : Covers (localByte l id) op := by
  intro q n eq
  rw [eq] at h
  exact h

structure Authorized (l : Layout) (id : Id) (code : Address → Prop) (e : Access) : Prop where
  fetch : ∀ g ∈ e.granules, ∀ n < g.2, code (g.1 + BitVec.ofNat 64 n)
  read : Operand l id e.read
  write : Operand l id e.write

open Discv5.LogDistance.RISCV64 (Site granulesAt)
private def codeEncoding : Discv5.LogDistance.RISCV64.Encoding → Discv5.LoadBE.RISCV64.Encoding
  | .compressed h => .compressed h
  | .base w => .base w

private def codeSite (site : Site) : Discv5.LoadBE.RISCV64.Site :=
  ⟨site.offset, codeEncoding site.encoding, site.instr, site.scalar⟩

private instance siteDecision (i : SiteIndex) :
    Decidable (ValidSite linkedBytes 84 (codeSite (siteAt i))) := by
  unfold ValidSite
  cases (codeSite (siteAt i)).encoding <;> infer_instance

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
private theorem codeGeometry (i : SiteIndex) : ValidSite linkedBytes 84 (codeSite (siteAt i)) :=
  (by decide +kernel : ∀ j : SiteIndex, ValidSite linkedBytes 84 (codeSite (siteAt j))) i

theorem authorize (o : Start p base l i id code initial) (k : SiteIndex) {e : Access}
    (fetch : e.granules = granulesAt (sitePC base k) (siteAt k).encoding)
    (reads : Operand l id e.read) (writes : Operand l id e.write) : Authorized l id (callerCode base).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro g member n fit
  rw [fetch] at member
  have same : Discv5.LoadBE.RISCV64.granulesAt (sitePC base k) (codeSite (siteAt k)).encoding =
      granulesAt (sitePC base k) (siteAt k).encoding := by
    cases enc : (siteAt k).encoding <;> simp [codeSite,codeEncoding,enc,
      Discv5.LoadBE.RISCV64.granulesAt,granulesAt]
  rw [← same] at member
  exact (covered_granules o.entry.callerValid o.entry.alignment (codeGeometry k) member n fit)

theorem frame_access (o : Start p base l i id code initial) (off w : Nat) (fit : off+w ≤ 112) :
    Operand l id (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.space.outer_valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 112; omega)

theorem byte_access (l : Layout) (id : Id) : Operand l id (some ((OnTalkReq.destination l id),1)) := by
  intro j hj
  right
  right
  have eq : j = 0 := by omega
  subst j
  exact BitVec.add_zero _

end Discv5.OnTalkReq.RISCV64
