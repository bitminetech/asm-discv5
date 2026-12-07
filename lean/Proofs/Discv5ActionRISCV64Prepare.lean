import Proofs.Discv5ActionRISCV64Scalar

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement Access pushState slotPC word_regs add_immediate)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

abbrev SiteIndex := Fin 49

def sitePC (base : Address) (i : SiteIndex) : Address := base + BitVec.ofNat 64 (siteAt i).offset

def fallPC (base : Address) (i : SiteIndex) : Address := sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def advance (base : Address) (i : SiteIndex) (s : Machine) : Machine := put s .nextPC (fallPC base i)

def intoReg (base : Address) (i : SiteIndex) (s : Machine) (dst : Gpr) (v : Address) : Machine :=
  put (dst.write (advance base i s) v) .PC (fallPC base i)

theorem put_word_next (s : Machine) (dst : Gpr) (v : Address) :
    (dst.write s v).regs.get? .nextPC = s.regs.get? .nextPC := by
  cases dst <;> first | rfl | exact read_put_other _ _ _ _ (by decide)

theorem read_after_advance (base : Address) (i : SiteIndex) (s : Machine) (src : Gpr) :
    src.read (advance base i s) = src.read s := by
  cases src <;> first | rfl | exact read_put_other _ _ _ _ (by decide)

theorem address_eq (base : Address) (i j : SiteIndex)
    (off : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    fallPC base i = sitePC base j := by
  unfold fallPC sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, off]

theorem IntoReg.frame {p : Placement} {initial u : Machine} (frame : Frame p initial u) (b : Address) (i : SiteIndex)
    (dst : Gpr) (v : Address) (modifiable : dst ≠ .x12) : Frame p initial (intoReg b i u dst v) :=
  (((frame.put .nextPC _ (by decide)).writeGpr dst v modifiable).put .PC _ (by decide))

theorem IntoReg.pc (b : Address) (i : SiteIndex) (u : Machine) (dst : Gpr) (v : Address) :
    (intoReg b i u dst v).regs.get? .PC = some (fallPC b i) := read_put _ _ _

theorem IntoReg.mem (b : Address) (i : SiteIndex) (u : Machine) (dst : Gpr) (v : Address) :
    (intoReg b i u dst v).mem = u.mem := by cases dst <;> rfl

theorem advance_preserves_read (b : Address) (i : SiteIndex) (s : Machine) (p : Placement) (a : Address) :
    readWord p (advance b i s) a = readWord p s a := rfl

theorem retire_write {p : Placement} {extent : Nat} {s u : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s u) (i : SiteIndex)
    (pc : u.regs.get? .PC = some (sitePC base i)) (dst : Gpr) (v : Address)
    (steps : (Discv5.Bucket.RISCV64.executeScalar (siteAt i).scalar).run (advance base i u) =
      .ok (.Retire_Success ()) (dst.write (advance base i u) v)) :
    Replay base (link s) u [observed u (sitePC base i) (siteAt i)] (intoReg base i u dst v) := by
  have next : (dst.write (advance base i u) v).regs.get? .nextPC = some (fallPC base i) := by
    rw [put_word_next]
    exact read_put _ _ _
  exact retire_at entry frame (site_mem i) pc steps next

theorem move_at {p : Placement} {extent : Nat} {s u : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s u) (i : SiteIndex)
    (pc : u.regs.get? .PC = some (sitePC base i)) (src dst : Gpr) (v : Address)
    (shape : (siteAt i).scalar = .RTYPE (.Regidx src.number, .Regidx 0, .Regidx dst.number, .ADD))
    (known : src.read u = some v) :
    Replay base (link s) u [observed u (sitePC base i) (siteAt i)] (intoReg base i u dst v) := by
  apply retire_write entry frame i pc
  rw [shape]
  have result := add_word (u := advance base i u) .zero src dst 0 v rfl
    ((read_after_advance base i u src).trans known)
  exact result.trans (congrArg (fun x : Address =>
    EStateM.Result.ok (ExecutionResult.Retire_Success ()) (dst.write (advance base i u) x)) (BitVec.zero_add v))

theorem memory_load_at {p : Placement} {extent : Nat} {s u : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s u) (i : SiteIndex)
    (pc : u.regs.get? .PC = some (sitePC base i)) (src dst : Gpr) (imm : BitVec 12)
    (shape : (siteAt i).scalar = .LOAD (imm, .Regidx src.number, .Regidx dst.number, false, 8))
    (pointer v : Address) (reg : src.read u = some pointer)
    (owned : ∀ j < 8, CanRead p s (pointer + imm.signExtend 64 + BitVec.ofNat 64 j))
    (aligned : (pointer + imm.signExtend 64).toNat % 8 = 0)
    (read : readWord p u (pointer + imm.signExtend 64) = v) :
    Replay base (link s) u [observed u (sitePC base i) (siteAt i)] (intoReg base i u dst v) := by
  apply retire_write entry frame i pc
  rw [shape]
  let ready := advance base i u
  have updated := frame.put .nextPC (fallPC base i) (by decide)
  have source := Gpr.run_read ready src pointer ((read_after_advance base i u src).trans reg)
  have loaded := load_word entry updated (.Regidx src.number) pointer (imm.signExtend 64) source owned aligned
  change (vmem_read (.Regidx src.number) (imm.signExtend 64) 8 (.Load .Data) false false false).run ready =
    .ok (.Ok (readWord p ready (pointer + imm.signExtend 64))) ready at loaded
  rw [advance_preserves_read, read] at loaded
  exact execute_word_load imm (.Regidx src.number) (.Regidx dst.number) v loaded (Gpr.run_write _ _ _)

theorem private_kept_gpr (p : Placement) (s : Machine) (base : Address) (n : Nat)
    (r : Register) (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) (notSP : r ≠ .x2) :
    (pushState p s base n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero =>
    unfold pushState Discv5.Bucket.RISCV64.allocation
    rw [read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notSP, read_put_other _ _ _ _ notNext]
  | succ n ih =>
    unfold pushState
    rwa [read_put_other _ _ _ _ notPC, word_regs, read_put_other _ _ _ _ notNext]

end Discv5.Action.RISCV64
