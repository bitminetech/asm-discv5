import ImportedProofs.Discv5LookupAdvance.X86_64Head
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def Guard (_initial _s : Cpu) :=
  True

theorem Start.loaded (o : Start l i peers d code initial)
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

theorem Start.text (o : Start l i peers d code initial) :
    ∀ q, code q → (byteView (frameState initial).mem).read8 q = (byteView initial.mem).read8 q :=
  fun q hit => o.save q (.inl (.inl hit)) (o.envelope.separate q hit)

theorem Pinned.text {next : Address} (h : Pinned l i code initial next s)
    (o : Start l i peers d code initial) : ∀ q, code q → (byteView s.mem).read8 q = (byteView initial.mem).read8 q := by
  intro q hit
  apply Eq.trans _ (o.text q hit)
  apply h.frame q (.inl hit)
  intro k hk eq
  apply o.envelope.separate q hit
  rw [eq,o.parent]
  exact mem_byte (o.parent ▸ o.envelope.outer_valid) (by change k < 80; omega)

theorem Pinned.cursor {z : Site} (h : Pinned l i code initial (sitePC initial.rip z) s)
    (o : Start l i peers d code initial) (_guard : Guard initial s) : Cursor initial z s :=
  ⟨h.pc,h.live,o.loaded (h.text o)⟩

theorem Pinned.slot_base {next : Address} (h : Pinned l i code initial next s) (o : Start l i peers d code initial) :
    s.regs.rsp = (outer l).base := by
  change s.regs.rsp = level l + BitVec.ofNat 64 l.linkBytes
  have diff := h.sp
  rw [← diff]
  have width : l.linkBytes = 8 := by
    unfold Layout.linkBytes
    rw [o.arch]
    rfl
  rw [width]
  exact (BitVec.sub_add_cancel s.regs.rsp 8#64).symm

end Discv5.LookupAdvance.X86_64
