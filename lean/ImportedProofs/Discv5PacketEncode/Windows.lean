import ImportedProofs.Discv5PacketEncode.SegmentBounds
import ImportedProofs.Discv5PacketEncode.Field
import ImportedProofs.Discv5PacketEncode.RecordLoan
import Models.Discv5PacketEncodeWindow

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Region Address)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def nativeRegion (r : Region) : Discv5.Baseline.Region := ⟨r.base,r.bytes⟩

def Layout.inputArea (l : Layout) : Region := ⟨l.head,528⟩

variable {l : Layout} {i : Input} {x : Address}

/-- Source bytes in the caller's header precede the authenticated output. -/
theorem Layout.Valid.before_output (valid : l.Valid i) (inHead : l.header.Contains x)
    (notOut : ¬l.output.Contains x) : l.inputArea.Contains x := by
  have span : l.head.toNat + 1064 ≤ 2^64 := valid.header.1
  have pos : l.output.base.toNat = l.head.toNat + 528 := by
    change (l.head + 528#64).toNat = _
    rw [BitVec.toNat_add,show (528#64).toNat = 528 by rfl]
    omega
  rw [Region.Contains,pos] at notOut
  change ¬(l.head.toNat + 528 ≤ x.toNat ∧ x.toNat < l.head.toNat + 528 + 536) at notOut
  change l.head.toNat ≤ x.toNat ∧ x.toNat < l.head.toNat + 1064 at inHead
  change l.head.toNat ≤ x.toNat ∧ x.toNat < l.head.toNat + 528
  omega

theorem window_of_slices {input output : Region} {dst src n : Address}
    (r : Segment.Inside ⟨src,n.toNat⟩ input) (w : Segment.Inside ⟨dst,n.toNat⟩ output)
    (apart : Region.Disjoint ⟨src,n.toNat⟩ ⟨dst,n.toNat⟩) :
    CopyWindow (nativeRegion input) (nativeRegion output) dst src n :=
  ⟨r.1,w.1,r.2,w.2,fun a ha hb => apart a ⟨ha,hb⟩⟩

def Field.owner (l : Layout) (k : Field) := if k = .wireIV then l.packet else l.output

theorem Field.Loan.window {k : Field} (h : k.Loan l) (v : l.Valid i) :
    CopyWindow (nativeRegion l.inputArea) (nativeRegion (k.owner l)) (k.dst l) (k.src l) k.count := by
  apply window_of_slices
  all_goals rw [Field.exact_count]
  · exact ⟨h.srcValid,fun a ha => v.before_output (h.srcInside a ha).1 (h.srcInside a ha).2⟩
  · refine ⟨h.dstValid,?_⟩
    intro a ha
    have dst := h.dstInside a ha
    unfold Field.owner
    by_cases wire : k = .wireIV
    · rw [if_pos wire] at dst ⊢
      exact dst
    · rw [if_neg wire] at dst ⊢
      exact dst.1
  · exact h.separate

theorem Layout.RecordLoan.window {dst src n : Address} (h : l.RecordLoan i dst src n) (v : l.Valid i) :
    CopyWindow (nativeRegion l.inputArea) (nativeRegion l.output) dst src n :=
  window_of_slices
    ⟨h.srcValid,fun a ha => v.before_output (h.srcInside a ha).2.1 (h.srcInside a ha).2.2⟩
    ⟨h.dstValid,fun a ha => (h.dstInside a ha).1⟩ h.separate

theorem Segment.Loan.window {f : Frame} {a : Authdata} {k : Segment} (h : k.Loan l f i a) :
    CopyWindow (nativeRegion (k.inputOwner l f)) (nativeRegion (k.outputOwner l f))
      (k.dst l f i a) (k.src l f) (k.count i a) :=
  window_of_slices h.source h.target h.apart

theorem protocol_window (valid : l.Valid i) (literal : Address)
    (code : Region.Valid ⟨literal,6⟩)
    (apart : Region.Disjoint ⟨literal,6⟩ l.output) :
    CopyWindow ⟨literal,6⟩ (nativeRegion l.output) (l.head+568#64) literal 6#64 := by
  have all := Segment.slice (off := 528) (count := 536) valid.header.1 (by change 528 + 536 ≤ 1064; decide)
  have output : l.output.Valid := all.1
  have dst := Segment.slice (off := 40) (count := 6) output (by change 40 + 6 ≤ 536; decide)
  have pos : l.output.base + BitVec.ofNat 64 40 = l.head + 568#64 := by
    change l.head + 528#64 + _ = _
    rw [BitVec.add_assoc]; rfl
  rw [pos] at dst
  exact window_of_slices (input := ⟨literal,6⟩) (output := l.output) (n := 6#64)
    ⟨code,fun _ h => h⟩ dst (fun a h => apart a ⟨h.1,dst.2 a h.2⟩)

end Discv5.PacketEncode
