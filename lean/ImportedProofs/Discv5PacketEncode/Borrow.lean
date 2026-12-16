import ImportedProofs.Discv5PacketEncode.CopyRegions
import ImportedProofs.Discv5PacketEncode.SeqWindow
import ImportedProofs.Discv5PacketEncode.HeaderOrder

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Discv5.Baseline (Address Region)

variable {l : Layout} {i : Input} {a : Authdata} {f : Frame} {text : Address → Prop}

/-- The input and output ranges passed to the byte helper, excluding
    the child's return slot even when the buffers are on the stack. -/
def Borrow (l : Layout) (f : Frame) (text : Address → Prop) (dst src : Address) (n : Nat) :=
  CopyRegions l f text ⟨src,n⟩ ⟨dst,n⟩

namespace Borrow

theorem narrow {input output : Region} {dst src len : Address}
    (rights : CopyRegions l f text input output) (window : CopyWindow input output dst src len) :
    Borrow l f text dst src len.toNat :=
  ⟨fun q h => rights.read q (window.read q h),
    fun q h => rights.write q (window.write q h),window.apart⟩

theorem field {h total : Nat} (w : Workspace l f i text)
    (ok : l.Correct i (.write h total)) (k : Field) :
    Borrow l f text (k.dst l) (k.src l) k.count.toNat :=
  narrow (.field w k) ((Field.accepted_loan w.valid ok k).window w.valid)

theorem protocol {q : Address} (w : Workspace l f i text)
    (valid : Crypto.Baseline.Region.Valid ⟨q,6⟩)
    (mapped : ∀ p, Region.Contains ⟨q,6⟩ p → text p) :
    Borrow l f text (l.head + 568#64) q 6 := by
  have zones := CopyRegions.literal w mapped
  exact narrow zones (protocol_window w.valid q valid (fun p hit => zones.apart p hit.1 hit.2))

theorem record (w : Workspace l f i text) (used : l.recordUsed i) :
    Borrow l f text (l.head + 722#64) l.recordData l.recordCount.toNat := by
  have loan := w.valid.record_loan used
  rw [← loan.source]
  exact narrow (.record w) (loan.window w.valid)

theorem segment (w : Workspace l f i text) (sizes : Buffers l i a) (k : Segment) :
    Borrow l f text (k.dst l f i a) (k.src l f) (k.count i a).toNat :=
  narrow (.segment w k) ((Segment.loan w.valid w.stack w.header w.packet sizes k).window)

theorem sequence (w : Workspace l f i text) :
    CopyTarget l f text l.sequenceRegion :=
  CopyTarget.header w w.sequence_window.2

end Borrow

theorem record_in_header {j : HeaderPoint} (route : j ∈ headerOrder i.flag)
    (record : i.flag = 2 → l.recordUsed i) (step : j = .record) : l.recordUsed i := by
  subst j
  apply record
  apply Decidable.byContradiction
  intro other
  unfold headerOrder at route
  split at route
  · simp at route
  · simp at route

end Discv5.PacketEncode
