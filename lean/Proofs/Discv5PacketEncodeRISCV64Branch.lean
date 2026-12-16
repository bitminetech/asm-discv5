import Proofs.Discv5PacketEncodeRISCV64Input

namespace Discv5.PacketEncode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement put_replace)
open Discv5.SetEndpoint.RISCV64 (decodeGPR decodeGPR_put_pc read_gpr_known branchTaken)

set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

variable {linked : LinkedImage} {stop : Address}

def branchState (s : Machine) (target : Address) : Machine := put (put s .nextPC target) .PC target

theorem branch_frame {p : Placement} {s t : Machine} (frame : Frame p s t) (target : Address) :
    Frame p s (branchState t target) := (frame.put .nextPC _ rfl).put .PC _ rfl

theorem site_aligned {p : Placement} {s : Machine} {base : Address}
    (entry : Ready linked p s base stop) (i : SiteIndex) :
    Sail.BitVec.access (sitePC linked base i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have even : (siteAt linked i).offset % 2 = 0 := by
    cases linked
    · exact (by decide +kernel : ∀ j : SiteIndex, (siteAt .runner j).offset % 2 = 0) i
    · exact (by decide +kernel : ∀ j : SiteIndex, (siteAt .node j).offset % 2 = 0) i
  have aligned := entry.alignment
  rw [sitePC,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem branch_register {p : Placement} {s : Machine} {base : Address}
    (entry : Ready linked p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC linked base i))
    (lhs rhs : regidx) (imm : BitVec 13) (test : bop)
    (op : (siteAt linked i).scalar = .BTYPE (imm, rhs, lhs, test))
    (a b : Address) (left : decodeGPR s lhs = some a) (right : decodeGPR s rhs = some b)
    (profile : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC linked base i)) =
      .ok true (put s .nextPC (fallPC linked base i)))
    (aligned : Sail.BitVec.access (sitePC linked base i + imm.signExtend 64) 0 = 0#1) :
    let selected := if branchTaken test a b then sitePC linked base i + imm.signExtend 64 else fallPC linked base i
    BodyReplay linked base stop s [(s,siteAt linked i)] (branchState s selected) := by
  dsimp only
  let ready := put s .nextPC (fallPC linked base i)
  let target := sitePC linked base i + imm.signExtend 64
  let selected : Address := if branchTaken test a b then target else fallPC linked base i
  have pc' : ready.regs.get? .PC = some (sitePC linked base i) :=
    (read_put_other _ _ _ _ (by decide)).trans atPC
  have ra := read_gpr_known ready lhs a ((decodeGPR_put_pc _ _ _).trans left)
  have rb := read_gpr_known ready rhs b ((decodeGPR_put_pc _ _ _).trans right)
  have jump := permit_jump ready target aligned profile
  change (jump_to (sitePC linked base i + sign_extend (m := 64) imm)).run ready = _ at jump
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt linked i).scalar).run ready =
      .ok (.Retire_Success ()) (put s .nextPC selected) := by
    rw [op]
    change (execute_BTYPE imm rhs lhs test).run ready = _
    have fall : ready = put s .nextPC (fallPC linked base i) := rfl
    have jumpEffect := jump.trans (congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ()))
      (put_replace s .nextPC (fallPC linked base i) target))
    cases test <;>
      simp only [execute_BTYPE, run_bind, ra, rb, run_pure, selected, branchTaken] <;>
      split <;> first | rfl | simpa only [run_bind, run_read ready .PC _ pc'] using jumpEffect
  exact retire_at entry i atPC effect (read_put _ _ _)

end Discv5.PacketEncode.RISCV64
