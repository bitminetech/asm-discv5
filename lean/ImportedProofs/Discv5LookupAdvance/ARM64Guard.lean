import ImportedProofs.Discv5LookupAdvance.ARM64Head
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def Guard (initial s : State) :=
  ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true

theorem Start.loaded (o : Start l i peers d code initial)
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
      (by change 4*j.val+k < 312; have := j.isLt; omega)
  have zero := byte 0 (by decide)
  simp only [BitVec.add_zero] at zero
  simp only [Memory.read32,BitVec.add_zero,zero,byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

theorem Start.text (o : Start l i peers d code initial) :
    ∀ q, code q → (pushed initial 6).mem.read8 q = initial.mem.read8 q :=
  fun q hit => o.save q (.inl (.inl hit)) (o.envelope.separate q hit)

theorem Pinned.text {next : Address} (h : Pinned l i code initial next s)
    (o : Start l i peers d code initial) : ∀ q, code q → s.mem.read8 q = initial.mem.read8 q := by
  intro q hit
  apply Eq.trans _ (o.text q hit)
  exact h.frame q (.inl hit)

theorem Pinned.cursor {z : Site} (h : Pinned l i code initial (sitePC initial.pc z) s)
    (o : Start l i peers d code initial) (guard : Guard initial s) : Cursor initial z s :=
  ⟨h.pc,h.live,o.loaded (h.text o) guard⟩

end Discv5.LookupAdvance.ARM64
