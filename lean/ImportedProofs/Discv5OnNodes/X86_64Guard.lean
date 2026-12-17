import ImportedProofs.Discv5OnNodes.X86_64Pins
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

def Guard (_initial _s : Cpu) :=
  True

theorem Start.loaded (o : Start l i d code initial)
    (same : ∀ q, code q → (byteView s.mem).read8 q = (byteView initial.mem).read8 q)
    : ImageLoaded initial.rip s.mem := by
  unfold ImageLoaded
  have loaded := o.entry.ownImage
  unfold ImageLoaded at loaded
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro j fit
  exact congrArg UInt8.ofBitVec
    (same _ (o.image _ (Bucket.X86_64.offset_in o.entry.codeValid (List.mem_range.mp fit))))

theorem Start.text (o : Start l i d code initial) :
    ∀ q, code q → (byteView (frameState initial).mem).read8 q = (byteView initial.mem).read8 q :=
  fun q hit => o.save.keep o.envelope q hit

theorem Pinned.text {next : Address} (h : Pinned l code initial next s)
    (o : Start l i d code initial) : ∀ q, code q → (byteView s.mem).read8 q = (byteView initial.mem).read8 q := by
  intro q hit
  apply Eq.trans _ (o.text q hit)
  exact h.frame q (.inl hit)

theorem Pinned.cursor {z : Site} (h : Pinned l code initial (sitePC initial.rip z) s)
    (o : Start l i d code initial) (_guard : Guard initial s) : Cursor initial z s :=
  ⟨h.pc,h.live,o.loaded (h.text o)⟩

end Discv5.OnNodes.X86_64
