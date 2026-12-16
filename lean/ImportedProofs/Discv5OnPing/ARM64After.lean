import ImportedProofs.Discv5OnPing.ARM64ToItem

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open Discv5.PacketEncode.ARM64 (fixedRegs)
variable {d : Table}

theorem Start.loaded (o : Start l i r code initial)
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
      (by change 4*j.val+k < 160; have := j.isLt; omega)
  have zero := byte 0 (by decide)
  simp only [BitVec.add_zero] at zero
  simp only [Memory.read32,BitVec.add_zero,zero,byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

theorem Start.after_item {xs} (o : Start l i r code initial)
    (data : Table.Incoming initial.mem l d)
    (before : Back l initial 10 s)
    (same : CallFrame l code (pushed initial 6).mem (uintCall initial.pc s).mem)
    (h : ItemArgs l d (uintCall initial.pc s))
    (entry : ItemUInt.ARM64.Entry (uintCall initial.pc s))
    (run : ItemUInt.ARM64.Completed (uintCall initial.pc s) t xs) :
    Back l initial 13 t ∧ CallFrame l code (pushed initial 6).mem t.mem ∧
    t.readReg64 .x1 = Table.status initial.mem l d := by
  have abi := links.uint.abi (uintCall initial.pc s) t xs entry run
  have eq := (links.uint.memorySafety (uintCall initial.pc s) t xs entry run).2
  have valid := h.status links.uint entry run
  have scalar := data.scalar_kept o.space.inner.valid (scratch_kept o.space o.save same)
  unfold Table.status at valid
  rw [scalar] at valid
  refine ⟨?_,same.trans (memory_frame eq),valid⟩
  have keep := abi.2.2.2
  have vv := congrArg State.vregs keep.ambient
  have fp := congrArg State.fpsr keep.ambient
  have tp := congrArg State.tpidrEl0 keep.ambient
  have fixed : fixedRegs t = fixedRegs s :=
    Prod.ext vv (Prod.ext fp (Prod.ext tp
      (keep.registers 18 (by decide) (by decide) (by decide) (by decide))))
  exact ⟨abi.1,abi.2.1.trans before.sp,
    (keep.registers 28 (by decide) (by decide) (by decide) (by decide)).trans before.work,
    fixed.trans before.fixed,abi.2.2.1⟩

end Discv5.OnPing.ARM64
