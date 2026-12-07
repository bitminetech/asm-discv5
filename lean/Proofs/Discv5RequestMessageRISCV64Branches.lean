import Proofs.Discv5RequestMessageRISCV64Prologue

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view jump_link)

set_option maxRecDepth 14000
set_option linter.unusedSimpArgs false


def sitePC (base : Address) (i : Fin 71) : Address :=
  base + BitVec.ofNat 64 (siteAt i).offset

def callEvent (base : Address) (i : Fin 71) : Access :=
  MsgFinish.RISCV64.observe (sitePC base i) (siteAt i) 0

def prepared (base : Address) (i : Fin 71) (s : Machine) : Machine :=
  put s .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)

def childState (base : Address) (i : Fin 71) (s : Machine) (target resume : Address) : Machine :=
  put (put (put (prepared base i s) .nextPC target) .x1 resume) .PC target

theorem child_frame {p : Placement} {s t : Machine} {base target resume : Address} {i : Fin 71}
    (frame : Frame p s t) : Frame p s (childState base i t target resume) :=
  ((((frame.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl)

theorem direct_call {p : Placement} {s t : Machine} {base target resume : Address} {i : Fin 71}
    (entry : Entry p s base) (frame : Frame p s t)
    (atPc : t.regs.get? .PC = some (sitePC base i)) (offset : BitVec 21)
    (opcode : (siteAt i).scalar = .JAL (offset, .Regidx 1))
    (targetEq : sitePC base i + offset.signExtend 64 = target)
    (resumeEq : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = resume)
    (aligned : Sail.BitVec.access target 0 = 0#1) :
    CallerReplay base (link s) t [callEvent base i] (childState base i t target resume) := by
  let current := prepared base i t
  have preparedFrame := frame.put .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width) rfl
  have pc : current.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans atPc
  have next : current.regs.get? .nextPC = some resume :=
    (read_put _ _ _).trans (congrArg some resumeEq)
  have native := jump_link (s := current) offset _ _ pc next (targetEq.symm ▸ aligned)
    (entry.platform.profile current preparedFrame.stable.1).1
  rw [targetEq] at native
  have eff : (executeScalar (siteAt i).scalar).run current =
      .ok (.Retire_Success ()) (put (put current .nextPC target) .x1 resume) := by
    rw [opcode]
    exact native
  have run := retire_at entry frame (site_mem i) atPc eff
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  have noData : effectiveAddress t (siteAt i) = 0 := by simp [effectiveAddress, opcode]
  simpa only [observed, childState, callEvent, noData] using run

end Discv5.RequestMessage.RISCV64
