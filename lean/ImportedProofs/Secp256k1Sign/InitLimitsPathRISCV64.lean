import ImportedProofs.Secp256k1Sign.InitSetupPathRISCV64
import ImportedProofs.Secp256k1Sign.InitSubnetPathRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RecordBuild.RISCV64 (ordinary StepOp Follows AccessReady projectAt expectedAt execute)
open Discv5.Reseed.RISCV64 (step_preserves_permission)

set_option maxRecDepth 54000
set_option maxHeartbeats 6000000

variable {l : LinkLayout} {base : Addr} {s : CPU}

theorem limits_path {c : Config} (installed : Installed l base s) (start : s.pc = base + 106)
    (h : LimitInput s.mem (s.reg 9) (s.reg 18) c)
    (access : LimitRights s.mem (s.reg 9) (s.reg 18)) :
    LogicalLocalPath l base s (limits l (cap4 c) (cap6 c))
      (runOps s (limitOps (cap4 c) (cap6 c))) := by
  let t := evalOps s copyLimits
  let u := evalOps t (capOps 128 32 16 (cap4 c))
  let v := evalOps u (capOps 136 128 24 (cap6 c))
  obtain ⟨tpc,tm,t7,tr⟩ := copy_limits s h
  have t9 : t.reg 9 = s.reg 9 := tr 9 (by decide) (by decide) (by decide)
  have ld4 : t.mem.read64 (t.reg 9 + 128) = c.subnet4.toBitVec := by
    rw [t9,show t.mem = _ from tm]
    exact h.afterTable.config.loaded.subnet4
  obtain ⟨upc,um,ur⟩ := cap_effect t 128 32 16 _ ld4
  have u7 : u.reg 7 = s.reg 18 + 2056 := (ur 7 (by decide) (by decide)).trans t7
  have u9 : u.reg 9 = s.reg 9 := (ur 9 (by decide) (by decide)).trans t9
  have uMem : u.mem = throughIPv4 s.mem (s.reg 18) c := by
    rw [show u.mem = _ from um,show t.mem = _ from tm,show t.reg 7 = _ from t7,BitVec.add_assoc]
    rfl
  have ld6 : u.mem.read64 (u.reg 9 + 136) = c.subnet6.toBitVec := by
    rw [u9,uMem]
    exact h.afterIPv4.config.loaded.subnet6
  obtain ⟨vpc,vm,vr⟩ := cap_effect u 136 128 24 _ ld6
  have v7 : v.reg 7 = s.reg 18 + 2056 := (vr 7 (by decide) (by decide)).trans u7
  have v9 : v.reg 9 = s.reg 9 := (vr 9 (by decide) (by decide)).trans u9
  have first := setup_path installed start access
  have it : Installed l base t := (first.resident installed).1
  have atT : LimitRights t.mem (s.reg 9) (s.reg 18) := access.next copyLimits
  have v4 : LogicalLocalPath l base t (capCode l (cap4 c) 49) u := by
    refine cap_path 140 49 128 32 16 _ (layout4 l) it ?_ ld4 ?_ ?_
    · rw [show t.pc = _ from tpc,start,BitVec.add_assoc];rfl
    · rw [t9]; exact atT.read 128 (by simp)
    · rw [show t.reg 7 = _ from t7]; exact atT.limit 16 (by simp)
  have iu : Installed l base u := (v4.resident it).1
  have atU : LimitRights u.mem (s.reg 9) (s.reg 18) := atT.next (capOps 128 32 16 (cap4 c))
  have v6 : LogicalLocalPath l base u (capCode l (cap6 c) 54) v := by
    refine cap_path 158 54 136 128 24 _ (layout6 l) iu ?_ ld6 ?_ ?_
    · rw [show u.pc = _ from upc,show t.pc = _ from tpc,start]
      simp [BitVec.add_assoc]
    · rw [u9]; exact atU.read 136 (by simp)
    · rw [u7]; exact atU.limit 24 (by simp)
  have iv := (v6.resident iu).1
  have atV : LimitRights v.mem (s.reg 9) (s.reg 18) := atU.next (capOps 136 128 24 (cap6 c))
  have last := flag_path iv
    (by rw [show v.pc = _ from vpc,show u.pc = _ from upc,show t.pc = _ from tpc,start]
        simp [BitVec.add_assoc])
    (by rw [v9]; exact atV.read 144 (by simp))
    (by rw [v7]; exact atV.limit 32 (by simp))
  have split (a b : Bool) : limits l a b = ((sites l).drop 40).take 9 ++
      (capCode l a 49 ++ (capCode l b 54 ++ ((sites l).drop 59).take 5)) := by
    cases l <;> cases a <;> cases b <;> rfl
  rw [split]
  simp only [limitOps,List.map_append,List.append_assoc,run_prefix]
  exact first.append (v4.append (v6.append last))

end Discv5.Init.RISCV64
