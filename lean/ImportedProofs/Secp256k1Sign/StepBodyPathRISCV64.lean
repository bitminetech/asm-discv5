import ImportedProofs.Secp256k1Sign.StepTaggedRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def bodyPath (load : Word → Word) (a size kind : Word) :=
  selector kind tags ++
    match picked kind tags with
    | some t => taggedPath load a size t
    | none => shellPath kind

theorem body_effect (s : CPU) (base : Word) (pc : s.pc = base+110) :
    Probed s (execute (bodyPath (s.mem.read64) (s.reg 22) (s.reg 6) (s.reg 7)) s) base
      (probe (s.mem.read64) (s.reg 22) (s.reg 6).toNat (s.reg 7).toNat) := by
  obtain ⟨ip,sz,rk,status,k⟩ := select_effect s base ordered pc
  have g := Guarded.of_kept k sz status

  rw [bodyPath,run_append]
  cases pick : picked (s.reg 7) tags with
  | some t =>
    rw [pick] at ip
    have h := tagged_effect _ base t ip
    rw [g.memory,g.position,g.size] at h
    rw [← picked_value pick] at h
    exact Probed.before g h
  | none =>
    rw [pick] at ip
    rw [other_probe pick]
    have hs := shell_effect _ base ip
    rw [rk] at hs
    obtain ⟨p,sz,status,k⟩ := hs
    rw [g.size] at p
    refine ⟨?_,g.trans (Guarded.of_kept k sz status)⟩
    simpa [and_assoc] using p

end Discv5.Step.RISCV64
