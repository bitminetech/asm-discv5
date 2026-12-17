import ImportedProofs.Discv5RequestsResend.ARM64Move
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

def Guard (initial s : State) :=
  ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true

theorem Start.loaded (o : Start l i a code initial)
    (same : ∀ q, code q → s.mem.read8 q = initial.mem.read8 q)
    (exec : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true)
    : ImageLoaded initial.pc s.mem := by
  intro j
  obtain ⟨align,_,word⟩ := o.entry.callerImage j
  refine ⟨align,exec j,Eq.trans ?_ word⟩
  have byte (k : Nat) (fit : k < 4) :
      s.mem.read8 (sitePC initial.pc j+BitVec.ofNat 64 k) =
      initial.mem.read8 (sitePC initial.pc j+BitVec.ofNat 64 k) := by
    apply same
    apply o.image
    unfold sitePC
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact Bucket.ARM64.offset_in o.entry.callerCodeValid
      (by change 4*j.val+k < 220; have := j.isLt; omega)
  have zero := byte 0 (by decide)
  simp only [BitVec.add_zero] at zero
  simp only [Memory.read32,BitVec.add_zero,zero,byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

theorem Pinned.cursor {idx : Nat} {z : Site}
    (h : Pinned l a code initial idx (sitePC initial.pc z) s)
    (o : Start l i a code initial) (guard : Guard initial s) : Cursor initial z s :=
  ⟨h.pc,h.live,o.loaded (fun q hit => (h.frame.text q hit).trans (save_text o.space o.save q hit)) guard⟩

def loopSite (idx : Nat) : Site := if idx = 32 then 48 else 16

theorem loop_step (j : Fin 32) : loopTarget (remaining j.val) = loopSite (j.val+1) := by
  have eq : remaining j.val = 1#64 ↔ j.val+1 = 32 := by
    unfold remaining
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat]
    change (32-j.val) % 2^64 = 1 ↔ j.val+1 = 32
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [loopTarget,loopSite,eq]

theorem Searching.next_slot
    (h : Searching l a code initial j.val (sitePC initial.pc 45) s)
    (o : Start l i a code initial) (guard : Guard initial s) :
    Replay initial.pc (continuation initial) s (advanceTrace initial.pc)
        (advanced initial.pc (remaining j.val) s) ∧
    Searching l a code initial (j.val+1) (sitePC initial.pc (loopSite (j.val+1)))
        (advanced initial.pc (remaining j.val) s) := by
  rw [← loop_step]
  exact ⟨(advance_run o.entry (h.cursor o guard) h.left).1,h.advance_pins⟩

theorem Searching.marker_step {v : BitVec 8}
    (h : Searching l a code initial j.val (sitePC initial.pc 18) s)
    (o : Start l i a code initial) (guard : Guard initial s)
    (read : s.mem.canRead ((record l j.val).base+124) 1 = true) (byte : marker s.mem l j.val = v) :
    Replay initial.pc (continuation initial) s (markerTrace initial.pc (record l j.val).base) (marked initial.pc v s) ∧
    Searching l a code initial j.val (sitePC initial.pc (markerTarget v)) (marked initial.pc v s) :=
  ⟨(marker_run o.entry (h.cursor o guard) h.slot read byte).1,h.mark_pins v⟩


end Discv5.RequestsResend.ARM64
