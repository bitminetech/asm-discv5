import ImportedProofs.Secp256k1Sign.InitFlagRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 32000
set_option maxHeartbeats 3500000

structure Limited (s t : CPU) (c : Config) : Prop where
  pc : t.pc = s.pc + 88
  memory : t.mem = limitStores s.mem (s.reg 18) c
  dst : t.reg 10 = s.reg 18
  entropy : t.reg 11 = s.reg 9 + 40
  kept : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 11 → r ≠ 17 → t.reg r = s.reg r

theorem limits_effect (s : CPU) {c : Config} (h : LimitInput s.mem (s.reg 9) (s.reg 18) c) :
    Limited s (runOps s (limitOps (cap4 c) (cap6 c))) c := by
  simp only [limitOps,List.map_append,List.append_assoc,run_prefix]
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
  have vMem : v.mem = throughIPv6 s.mem (s.reg 18) c := by
    rw [show v.mem = _ from vm,uMem,u7,BitVec.add_assoc]
    rfl
  have ldf : v.mem.read64 (v.reg 9 + 144) = c.limitLan.toBitVec := by
    rw [v9,vMem]
    exact h.afterIPv6.config.loaded.limitLan
  obtain ⟨pc,mem,dst,entropy,kept⟩ := flag_effect v _ ldf
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (runOps v flagOps).pc = _
    rw [pc,show v.pc = _ from vpc,show u.pc = _ from upc,show t.pc = _ from tpc]
    simp [BitVec.add_assoc]
  · rw [vMem,v7,BitVec.add_assoc] at mem
    exact mem
  · exact dst.trans ((vr 18 (by decide) (by decide)).trans
      ((ur 18 (by decide) (by decide)).trans (tr 18 (by decide) (by decide) (by decide))))
  · rw [v9] at entropy
    exact entropy
  · intro r a b d e f g
    exact (kept r a e f).trans ((vr r a b).trans ((ur r a b).trans (tr r a d g)))

end Discv5.Init.RISCV64
