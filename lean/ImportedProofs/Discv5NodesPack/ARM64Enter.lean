import ImportedProofs.Discv5NodesPack.ARM64Inv

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

theorem Start.loaded (o : Start l i r flag code initial)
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
      (by change 4*j.val+k < 184; have := j.isLt; omega)
  have zero := byte 0 (by decide)
  simp only [BitVec.add_zero] at zero
  simp only [Memory.read32,BitVec.add_zero,zero,byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

theorem Here.cursor {idx count : Address} (o : Start l I R flag code initial)
    (w : Here l code initial flag r i idx count j s)
    (exec : ∀ k : Site, s.mem.canExec (sitePC initial.pc k) 4 = true) :
    Cursor initial j s :=
  ⟨w.pc,w.regs.live,o.loaded (s := s) w.mem.text exec⟩

theorem Start.enter (o : Start l i r flag code initial) :
    Here l code initial flag r i r.lo (num 0) 13 (first initial) := by
  have inputs := o.data.transfer (o.save.data o.space o.data.valid)
  have saved : SameBytes (pushed initial 6).mem (pushed initial 6).mem (outer l) :=
    .refl _ o.space.valid
  have mem : Storage l code initial r i (first initial) :=
    ⟨inputs,o.save.text o.space,saved⟩
  have zero : r.lo = 0#64 := by rw [Request.lo,o.zero]
  refine ⟨rfl,?_,mem⟩
  rw [zero]
  exact ⟨o.work,rfl,o.count,o.mode,o.total,rfl,rfl,o.sp,o.entry.running⟩

end Discv5.NodesPack.ARM64
