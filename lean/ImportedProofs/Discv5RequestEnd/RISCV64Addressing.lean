import ImportedProofs.Discv5RequestEnd.Permissions
import ImportedProofs.Discv5RequestEnd.RISCV64Cost
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open LookupStart (privateByte Compatible)
open SendMessage (Every Covers)

def localByte (l : Layout) (q : Address) :=
  (own l).Contains q ∨ (LookupAdvance.outer l).Contains q ∨ l.scratch.Contains q ∨ l.stateArea.Contains q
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
theorem authorize (o : Start p base l i book d code initial) (k : SiteIndex) {e : Access}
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

theorem frame_access (o : Start p base l i book d code initial) (off w : Nat) (fit : off+w ≤ 112) :
    Operand l (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.envelope.valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 112; omega)

theorem work_access (o : Start p base l i book d code initial) (off : Nat) (fit : off+8 ≤ 32) :
    Operand l (some (l.scratch.base+BitVec.ofNat 64 off,8)) := by
  intro k hk
  right; right; left
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have room := o.space.valid.room
  exact mem_byte o.space.valid.scratch.1 (by omega)

theorem lookup_access (o : Start p base l i book d code initial) (j : Fin 4) :
    Operand l (some ((lookupArea l j).base+32,8)) := by
  intro r hr
  right; right; right
  change l.stateArea.Contains ((lookupArea l j).base + BitVec.ofNat 64 32 + _)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have sub := lookup_inside o.space.valid j
  exact sub.2 _ (mem_byte sub.1 (by change 32+r < 1848; omega))

theorem state_access {size : Nat}
    (area : SendMessage.Within (⟨q,size⟩ : Crypto.Baseline.Region) l.stateArea) :
    Operand l (some (q,size)) :=
  fun _ fit => .inr (.inr (.inr (area.2 _ (mem_byte area.1 fit))))

theorem request_access (o : Start p base l i book d code initial) (off : Nat) (small : off+1 ≤ 152) :
    Operand l (some (i.request+BitVec.ofNat 64 off,1)) := by
  obtain ⟨r,data⟩ := o.before
  have area := record_inside o.space.valid r.isLt
  rw [data.layout.req]
  exact state_access ((SendMessage.offset_within (off := off) (n := 1) area.1 small (by decide)).trans area)

theorem peer_access (o : Start p base l i book d code initial) (small : n < NodeFind.slotCount)
    (off size : Nat) (fit : off+size ≤ 448) (pos : 0 < size) :
    Operand l (some (peerBase i n+BitVec.ofNat 64 off,size)) := by
  obtain ⟨r,data⟩ := o.before
  exact state_access (o.node_cell data.layout.nodes small fit pos)

theorem answer_access (o : Start p base l i book d code initial) (within : InRange i (.body (.respond n))) :
    Operand l (some (Reference.CandidateFind.slotAddress i.lookupBase n + 104,8)) := by
  obtain ⟨r,data⟩ := o.before
  obtain ⟨purpose,active,hit⟩ := within
  let j : Fin 16 := ⟨n,candidate_fit (data.layout.valid purpose active) hit⟩
  have sub := lookup_inside o.space.valid i.lookup.lookup
  have address : (LookupAdvance.candidateArea l i.lookup.lookup j).base =
      Reference.CandidateFind.slotAddress i.lookupBase n := by
    rw [LookupAdvance.candidate_address,data.layout.lookup]
  rw [← address]
  apply state_access
  rw [← LookupAdvance.flag_base]
  exact (LookupAdvance.flag_in j sub.1).trans sub

end Discv5.RequestEnd.RISCV64
