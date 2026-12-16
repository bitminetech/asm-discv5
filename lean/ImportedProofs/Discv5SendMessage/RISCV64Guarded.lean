import ImportedProofs.Discv5SendMessage.Operands
import ImportedProofs.Discv5SendMessage.RISCV64Labels

namespace Discv5.SendMessage.RISCV64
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

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.RISCV64 (stack pushState OrdinaryWordWrite Access)
variable {initial : Machine} {c : Context p l i code}

structure Authorized (l : Layout) (code : Address → Prop) (e : Access) : Prop where
  fetch : ∀ g ∈ e.granules, ∀ n < g.2, code (g.1 + BitVec.ofNat 64 n)
  read : Operand l e.read
  write : Operand l e.write

def Inspected (l : Layout) (code : Address → Prop) : Label → Prop
  | .body xs => Every (Authorized l code) xs
  | _ => True

open Discv5.LogDistance.RISCV64 (Site granulesAt)
private def codeEncoding : Discv5.LogDistance.RISCV64.Encoding → Discv5.LoadBE.RISCV64.Encoding
  | .compressed h => .compressed h
  | .base w => .base w

private def codeSite (site : Site) : Discv5.LoadBE.RISCV64.Site :=
  ⟨site.offset, codeEncoding site.encoding, site.instr, site.scalar⟩

private instance siteDecision (i : SiteIndex) :
    Decidable (ValidSite linkedBytes 316 (codeSite (siteAt i))) := by
  unfold ValidSite
  cases (codeSite (siteAt i)).encoding <;> infer_instance

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
private theorem codeGeometry (i : SiteIndex) : ValidSite linkedBytes 316 (codeSite (siteAt i)) :=
  (by decide +kernel : ∀ j : SiteIndex, ValidSite linkedBytes 316 (codeSite (siteAt j))) i

theorem authorize (o : Origin c initial) (k : SiteIndex) {e : Access}
    (fetch : e.granules = granulesAt (sitePC c.base k) (siteAt k).encoding)
    (reads : Operand l e.read) (writes : Operand l e.write) : Authorized l (callerCode c.base).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro g member n fit
  rw [fetch] at member
  have same : Discv5.LoadBE.RISCV64.granulesAt (sitePC c.base k) (codeSite (siteAt k)).encoding =
      granulesAt (sitePC c.base k) (siteAt k).encoding := by
    cases enc : (siteAt k).encoding <;> simp [codeSite,codeEncoding,enc,
      Discv5.LoadBE.RISCV64.granulesAt,granulesAt]
  rw [← same] at member
  exact (covered_granules o.entry.callerValid o.entry.alignment (codeGeometry k) member n fit)

theorem stack_access (o : Origin c initial) (n off w : Nat)
    (fit : n ≤ 112) (endAt : off + w ≤ n) (pos : 0 < w) :
    Operand l (some (stackPointer initial - BitVec.ofNat 64 n + BitVec.ofNat 64 off,w)) := by
  rw [← o.sp]
  refine stack_operand o.v n off w ?_ ?_ pos
  · rw [Layout.depth_exact,o.a]
    exact fit.trans (by decide)
  · exact endAt.trans (Nat.le_add_right _ _)

end Discv5.SendMessage.RISCV64
