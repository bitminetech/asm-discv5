import ImportedProofs.Discv5Timers.Loans
import ImportedProofs.Discv5Timers.ARM64Start

noncomputable section
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

open SendMessage (Layout)
open RequestDispatch
open LookupAdvance (Unchanged)


set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)

variable {l : Layout} {i : Input} {b : Calls} {allocated : Bool} {code : Word → Prop} {initial s t u : State}
variable {op : Op} {j : Nat} {c : Driver l i b allocated code initial}

open Discv5.Bucket.ARM64 (stack savedBytes saved_length setupTrace)

theorem Start.loaded (o : Start l i b allocated code initial)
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
      (by change 4*j.val+k < 396; have := j.isLt; omega)
  have zero := byte 0 (by decide)
  simp only [BitVec.add_zero] at zero
  simp only [Memory.read32,BitVec.add_zero,zero,byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

structure PreservedRegs (s t : State) : Prop where
  ptr : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  slot : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  count : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  clock : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  winner : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  work : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)

structure AtChild (l : Layout) (u : State) : Prop where
  sp : u.sp = (top l)
  live : u.status = .Running

structure Handoff (l : Layout) (code : Address → Prop) (initial s u : State)
    (target back : Address) : Prop extends AtChild l u where
  pc : u.pc = target
  back : continuation u = back
  setup : Setup l code s.mem u.mem
  saved : PreservedRegs s u
  fixed : fixedRegs u = fixedRegs initial

variable {target back : Word}

theorem Handoff.resume {next : Op} (o : Start l i b allocated code initial) (h : Pinned l i code initial op s)
    (call : Handoff l code initial s u target (sitePC initial.pc (position next)))
    (ret : Returned u t)
    (save : Retained l code u.mem t.mem)
    (exec : ∀ j : Site, t.mem.canExec (sitePC initial.pc j) 4 = true) :
    Pinned l i code initial next t ∧ PreservedRegs s t := by
  have frame : Retained l code (pushed initial 6).mem t.mem :=
    fun q hit => (save q hit).trans ((call.setup q (.inl hit)).trans (h.frame q hit))
  have kept : PreservedRegs s t :=
    ⟨(ret.saved 19 (by decide) (by decide)).trans call.saved.ptr,
     (ret.saved 20 (by decide) (by decide)).trans call.saved.slot,
     (ret.saved 21 (by decide) (by decide)).trans call.saved.count,
     (ret.saved 22 (by decide) (by decide)).trans call.saved.clock,
     (ret.saved 23 (by decide) (by decide)).trans call.saved.winner,
     (ret.saved 28 (by decide) (by decide)).trans call.saved.work⟩
  have loaded := o.loaded (s := t) (fun q hit => (frame q (.inl hit)).trans (o.text q hit)) exec
  refine ⟨⟨⟨ret.pc.trans call.back,ret.running,loaded⟩,
    ret.sp.trans call.sp,kept.work.trans h.work,ret.fixed.trans call.fixed,
    frame,kept.ptr.trans h.ptr,kept.clock.trans h.clock⟩,kept⟩

end Discv5.Timers.ARM64
