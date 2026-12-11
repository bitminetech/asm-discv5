import Proofs.Discv5NodeAddRISCV64Register
import Proofs.Discv5SetEndpointRISCV64Control

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Encoding)
open Discv5.Bucket.RISCV64 (Placement put_replace)
open Discv5.SetEndpoint.RISCV64 (decodeGPR decodeGPR_put_pc read_gpr_known branchTaken)

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

def branchState (s : Machine) (target : Address) : Machine := put (put s .nextPC target) .PC target

theorem branch_frame {p : Placement} {s t : Machine} (frame : Frame p s t) (target : Address) :
    Frame p s (branchState t target) := (frame.put .nextPC _ rfl).put .PC _ rfl

theorem site_aligned {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (i : SiteIndex) :
    Sail.BitVec.access (sitePC base i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have ⟨⟨even, fit⟩, _⟩ := image_site (listed i)
  have len : Image.riscv64.length = 354 := by decide
  have width : 0 < (siteAt i).encoding.width := by
    cases (siteAt i).encoding <;> simp [Encoding.width]
  have valid := entry.textValid (callerCode base) (by simp [codeRegions])
  have bounded : base.toNat + 356 ≤ 2^64 := valid
  have aligned := entry.alignment
  unfold sitePC
  have offSmall : (siteAt i).offset < 2^64 := by omega
  have sumSmall : base.toNat + (siteAt i).offset < 2^64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offSmall, Nat.mod_eq_of_lt sumSmall]
  omega

theorem branch_register {p : Placement} {initial s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (lhs rhs : regidx) (imm : BitVec 13) (test : bop)
    (op : (siteAt i).scalar = .BTYPE (imm, rhs, lhs, test))
    (a b : Address) (left : decodeGPR s lhs = some a) (right : decodeGPR s rhs = some b)
    (aligned : Sail.BitVec.access (sitePC base i + imm.signExtend 64) 0 = 0#1) :
    let selected := if branchTaken test a b then sitePC base i + imm.signExtend 64 else fallPC base i
    NativeStep base s (observed s (sitePC base i) (siteAt i)) (branchState s selected) := by
  dsimp only
  let ready := put s .nextPC (fallPC base i)
  let target := sitePC base i + imm.signExtend 64
  let selected : Address := if branchTaken test a b then target else fallPC base i
  have pc' : ready.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans atPC
  have ra := read_gpr_known ready lhs a ((decodeGPR_put_pc _ _ _).trans left)
  have rb := read_gpr_known ready rhs b ((decodeGPR_put_pc _ _ _).trans right)
  have jump := permit_jump ready target aligned (entry.platform.profile ready (frame.put .nextPC _ rfl).1.1).1
  change (jump_to (sitePC base i + sign_extend (m := 64) imm)).run ready = _ at jump
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) (put s .nextPC selected) := by
    rw [op]
    change (execute_BTYPE imm rhs lhs test).run ready = _
    have fall : ready = put s .nextPC (fallPC base i) := rfl
    have jumpEffect := jump.trans (congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ()))
      (put_replace s .nextPC (fallPC base i) target))
    cases test <;>
      simp only [execute_BTYPE, run_bind, ra, rb, run_pure, selected, branchTaken] <;>
      split <;> first | rfl | simpa only [run_bind, run_read ready .PC _ pc'] using jumpEffect
  exact retire_at i entry frame atPC effect (read_put _ _ _)

theorem jump_register_zero {p : Placement} {initial s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (imm : BitVec 21) (op : (siteAt i).scalar = .JAL (imm, .Regidx 0))
    (aligned : Sail.BitVec.access (sitePC base i + imm.signExtend 64) 0 = 0#1) :
    NativeStep base s (observed s (sitePC base i) (siteAt i))
      (branchState s (sitePC base i + imm.signExtend 64)) := by
  let ready := put s .nextPC (fallPC base i)
  let target := sitePC base i + imm.signExtend 64
  have pc : ready.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans atPC
  have next : ready.regs.get? .nextPC = some (fallPC base i) := read_put _ _ _
  have grant := permit_jump ready target aligned (entry.platform.profile ready (frame.put .nextPC _ rfl).1.1).1
  change (jump_to (sitePC base i + sign_extend (m := 64) imm)).run ready = _ at grant
  have zeroWrite (m : Machine) : (wX_bits (.Regidx 0) (fallPC base i)).run m = .ok () m := rfl
  have changePC : put ready .nextPC target = put s .nextPC target :=
    put_replace s .nextPC (fallPC base i) target
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
    rw [op]
    change (execute_JAL imm (.Regidx 0)).run ready = _
    simp only [execute_JAL, get_next_pc, run_bind, run_pure, run_read ready .PC _ pc, run_read ready .nextPC _ next,
      grant, zeroWrite, changePC]
  exact retire_at i entry frame atPC effect (read_put _ _ _)

end Discv5.NodeAdd.RISCV64
