import Proofs.Discv5PacketEncodeRISCV64Fixed

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 4800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

inductive Transfer where
  | copyIv | copyProtocol | copyNonce | copySource | copySignature | copyKey | copyRecord | copyIdNonce | storeSequence | copyMask | ctr | copyIvOut | copyMasked | gcm | copySealed
  deriving DecidableEq

def Transfer.site : Transfer → SiteIndex
  | .copyIv => 51
  | .copyProtocol => 55
  | .copyNonce => 63
  | .copySource => 73
  | .copySignature => 83
  | .copyKey => 86
  | .copyRecord => 91
  | .copyIdNonce => 95
  | .storeSequence => 98
  | .copyMask => 120
  | .ctr => 125
  | .copyIvOut => 132
  | .copyMasked => 135
  | .gcm => 150
  | .copySealed => 155

def Transfer.resume : Transfer → SiteIndex
  | .copyIv => 52
  | .copyProtocol => 56
  | .copyNonce => 64
  | .copySource => 74
  | .copySignature => 84
  | .copyKey => 87
  | .copyRecord => 92
  | .copyIdNonce => 96
  | .storeSequence => 99
  | .copyMask => 121
  | .ctr => 126
  | .copyIvOut => 133
  | .copyMasked => 136
  | .gcm => 151
  | .copySealed => 156

def Transfer.offset (linked : LinkedImage) : Transfer → Address
  | .copyIv => -3216
  | .copyProtocol => -3216
  | .copyNonce => -3216
  | .copySource => -3216
  | .copySignature => -3216
  | .copyKey => -3216
  | .copyRecord => -3216
  | .copyIdNonce => -3216
  | .storeSequence => -3024
  | .copyMask => -3216
  | .ctr => if linked = .node then 19488 else 18304
  | .copyIvOut => -3216
  | .copyMasked => -3216
  | .gcm => if linked = .node then 19680 else 18496
  | .copySealed => -3216

def Transfer.immediate (linked : LinkedImage) : Transfer → BitVec 21
  | .copyIv => -3356
  | .copyProtocol => -3370
  | .copyNonce => -3396
  | .copySource => -3432
  | .copySignature => -3468
  | .copyKey => -3480
  | .copyRecord => -3494
  | .copyIdNonce => -3506
  | .storeSequence => -3322
  | .copyMask => -3592
  | .ctr => if linked = .node then 19100 else 17916
  | .copyIvOut => -3626
  | .copyMasked => -3636
  | .gcm => if linked = .node then 19210 else 18026
  | .copySealed => -3704

def Transfer.target (linked : LinkedImage) (base : Address) (k : Transfer) := base + k.offset linked

open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Bucket.RISCV64 (put_replace)

def dispatchTo (s : Machine) (dest ret : Address) :=
  put (put (put s .nextPC dest) .x1 ret) .PC dest

private theorem jump_child {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready linked p s base stop) (i j : SiteIndex) (pc : s.regs.get? .PC = some (sitePC linked base i))
    (destPC : Address) (imm : BitVec 21)
    (op : (siteAt linked i).scalar = .JAL (imm,.Regidx 1))
    (ret : fallPC linked base i = sitePC linked base j)
    (dest : sitePC linked base i + imm.signExtend 64 = destPC)
    (aligned : Sail.BitVec.access (destPC) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC linked base i)) =
      .ok true (put s .nextPC (fallPC linked base i))) :
    BodyReplay linked base stop s [(s,siteAt linked i)]
      (dispatchTo s (destPC) (sitePC linked base j)) := by
  let ready := put s .nextPC (fallPC linked base i)
  have pc' : ready.regs.get? .PC = some (sitePC linked base i) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have next : ready.regs.get? .nextPC = some (sitePC linked base j) :=
    (read_put _ _ _).trans (congrArg some ret)
  have grant := permit_jump ready (sitePC linked base i + imm.signExtend 64) (by rw [dest]; exact aligned) zca
  rw [dest] at grant
  have jump : (jump_to (sitePC linked base i + sign_extend (m := 64) imm)).run ready =
      .ok (.Retire_Success ()) (put s .nextPC (destPC)) := by
    change (jump_to (sitePC linked base i + imm.signExtend 64)).run ready = _
    rw [dest,grant]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ()))
      (put_replace s .nextPC (fallPC linked base i) _)
  have write (t : Machine) : (wX_bits (.Regidx 1) (sitePC linked base j)).run t =
      .ok () (put t .x1 (sitePC linked base j)) := rfl
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt linked i).scalar).run ready =
      .ok (.Retire_Success ()) (put (put s .nextPC (destPC)) .x1 (sitePC linked base j)) := by
    rw [op]
    change (execute_JAL imm (.Regidx 1)).run ready = _
    simp only [execute_JAL, get_next_pc, run_bind, run_pure, run_read ready .PC _ pc',
      run_read ready .nextPC _ next, jump, write]
  exact retire_at entry i pc effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem transfer_path (k : Transfer) (entry : Ready linked p s base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base k.site))
    (aligned : Sail.BitVec.access (k.target linked base) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC linked base k.site)) =
      .ok true (put s .nextPC (fallPC linked base k.site))) :
    BodyReplay linked base stop s [(s,siteAt linked k.site)]
      (dispatchTo s (k.target linked base) (sitePC linked base k.resume)) := by
  have op : (siteAt linked k.site).scalar = .JAL (k.immediate linked,.Regidx 1) := by
    cases k <;> cases linked <;> rfl
  have edge : fallPC linked base k.site = sitePC linked base k.resume := by
    rw [fallPC,sitePC,BitVec.add_assoc]
    cases k <;> cases linked <;> rfl
  have delta : sitePC linked base k.site + (k.immediate linked).signExtend 64 = k.target linked base := by
    rw [sitePC,BitVec.add_assoc]
    cases k <;> cases linked <;> rfl
  exact jump_child entry k.site k.resume pc _ _ op edge delta aligned zca

end Discv5.PacketEncode.RISCV64
