import ImportedProofs.Secp256k1Sign.StepFieldPathRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

theorem Guarded.of_kept {s t : CPU} (k : Kept s t) (sz : t.reg 6 = s.reg 6)
    (status : t.reg 10 = s.reg 10) : Guarded s t :=
  ⟨⟨k.memory,k.stack,k.node,fun r lo _ => k.args r lo⟩,sz,status⟩

theorem Probed.before {s u v : CPU} {base : Word} {p : Probe} (g : Guarded s u)
    (h : Probed u v base p) : Probed s v base p := by
  cases p with
  | localResult ok => exact ⟨h.1,g.trans h.2⟩
  | owned key len => exact ⟨h.1,h.2.1,h.2.2.1,g.toFrame.trans h.2.2.2⟩

def taggedPath (load : Word → Word) (a size : Word) (t : Tag) :=
  if size.toNat < t.minimum then ((minimumCode t).map ordinary)
  else ((minimumCode t).map ordinary) ++ fieldPath load a size t

theorem tagged_effect (s : CPU) (base : Word) (t : Tag)
    (pc : s.pc = base + BitVec.ofNat 64 (bodyOffset (some t))) :
    Probed s (execute (taggedPath (s.mem.read64) (s.reg 22) (s.reg 6) t) s) base
      (probe (s.mem.read64) (s.reg 22) (s.reg 6).toNat t.value.toNat) := by
  obtain ⟨ip,sz,status,k⟩ := minimum_effect s base t pc
  have g := Guarded.of_kept k sz status
  rw [t.check,taggedPath]
  by_cases small : (s.reg 6).toNat < t.minimum
  · rw [if_pos small] at ip
    rw [if_pos small,if_pos small]
    exact ⟨ip,g⟩
  rw [if_neg small] at ip
  rw [if_neg small,if_neg small,run_append]
  have h := fields_effect _ base t ip (by rw [g.size]; exact Nat.le_of_not_lt small)
  rw [g.memory,g.position,g.size] at h
  exact Probed.before g h

end Discv5.Step.RISCV64
