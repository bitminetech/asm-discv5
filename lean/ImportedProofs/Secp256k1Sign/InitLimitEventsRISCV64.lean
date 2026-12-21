import ImportedProofs.Secp256k1Sign.InitCapEventsRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary wrapperObservations scalarTrace scalar_observations)
open Discv5.Reseed.RISCV64 (fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 6500000
set_option maxRecDepth 46000

def remaining (pc q p : Addr) (a b : Bool) :=
  let d := p + 2056
  capTrace (pc+34) q d 128 16 a ++
    (capTrace (pc+34+18) q d 136 24 b ++ lanTrace (pc+34+18+18) q d)

theorem limits_events (s : CPU) (l : LinkLayout) {c : Config} (h : LimitInput s.mem (s.reg 9) (s.reg 18) c) :
    wrapperObservations s (limits l (cap4 c) (cap6 c)) =
      scalarTrace s copyLimits ++ remaining s.pc (s.reg 9) (s.reg 18) (cap4 c) (cap6 c) := by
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
  rw [limits_trace]
  change scalarTrace s copyLimits ++ (scalarTrace t (capOps 128 32 16 (cap4 c)) ++
    (scalarTrace u (capOps 136 128 24 (cap6 c)) ++ lanTrace v.pc (v.reg 9) (v.reg 7))) = _
  have a : scalarTrace t (capOps 128 32 16 (cap4 c)) =
      capTrace t.pc (t.reg 9) (t.reg 7) 128 16 (cap4 c) := cap_events t 128 32 16 _ ld4
  have b : scalarTrace u (capOps 136 128 24 (cap6 c)) =
      capTrace u.pc (u.reg 9) (u.reg 7) 136 24 (cap6 c) := cap_events u 136 128 24 _ ld6
  rw [a,b,v9,v7,u9,u7,t9,show t.reg 7 = _ from t7,show v.pc = _ from vpc,
    show u.pc = _ from upc,show t.pc = _ from tpc]
  rfl

theorem caps_public {a b : Config} (pub : Public a b) : cap4 a = cap4 b ∧ cap6 a = cap6 b := by
  rw [cap4,cap4,cap6,cap6,pub.subnet4,pub.subnet6]
  exact ⟨rfl,rfl⟩

end Discv5.Init.RISCV64
