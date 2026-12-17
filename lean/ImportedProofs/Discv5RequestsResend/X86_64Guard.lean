import ImportedProofs.Discv5RequestsResend.X86_64Move
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

def Guard (_initial _s : Cpu) :=
  True

theorem Start.loaded (o : Start l i a code initial)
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

theorem Pinned.cursor {idx : Nat} {z : Site}
    (h : Pinned l a code initial idx (sitePC initial.rip z) s)
    (o : Start l i a code initial) (_guard : Guard initial s) : Cursor initial z s :=
  ⟨h.pc,h.live,o.loaded (fun q hit => (h.frame.text q hit).trans (save_text o.space o.save q hit))⟩

def loopSite (idx : Nat) : Site := if idx = 32 then 45 else 12

theorem loop_step (j : Fin 32) : loopTarget (remaining j.val) = loopSite (j.val+1) := by
  have eq : remaining j.val = 1#64 ↔ j.val+1 = 32 := by
    unfold remaining
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat]
    change (32-j.val) % 2^64 = 1 ↔ j.val+1 = 32
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [loopTarget,loopSite,eq]

theorem Searching.next_slot
    (h : Searching l a code initial j.val (sitePC initial.rip 42) s)
    (o : Start l i a code initial) (guard : Guard initial s) :
    Replay initial.rip (continuation initial) s (advanceTrace initial.rip)
        (advanced initial.rip (remaining j.val) s) ∧
    Searching l a code initial (j.val+1) (sitePC initial.rip (loopSite (j.val+1)))
        (advanced initial.rip (remaining j.val) s) := by
  rw [← loop_step]
  exact ⟨(advance_run o.entry (h.cursor o guard) h.left (o.valid _)).1,h.advance_pins⟩

theorem Searching.marker_step {v : BitVec 8}
    (h : Searching l a code initial j.val (sitePC initial.rip 14) s)
    (o : Start l i a code initial) (guard : Guard initial s)
    (_read : True) (byte : marker (byteView s.mem) l j.val = v) :
    Replay initial.rip (continuation initial) s (markerTrace initial.rip (record l j.val).base) (marked initial.rip v s) ∧
    Searching l a code initial j.val (sitePC initial.rip (markerTarget v)) (marked initial.rip v s) :=
  ⟨(marker_run o.entry (h.cursor o guard) h.slot byte (o.valid _)).1,h.mark_pins v⟩


end Discv5.RequestsResend.X86_64
