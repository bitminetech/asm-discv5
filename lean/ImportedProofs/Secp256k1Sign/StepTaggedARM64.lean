import ImportedProofs.Secp256k1Sign.StepFieldPathARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

theorem Guarded.of_regs {s t : State} (status : t.status = s.status) (sp : t.sp = s.sp)
    (m : t.mem = s.mem) (r : t.regs = s.regs) : Guarded s t := by
  refine ⟨⟨status,sp,m,fun _ _ => ?_⟩,?_,?_⟩ <;> simp only [State.readReg64,r]

theorem Probed.before {s u v : State} {base : Word} {p : Probe} (g : Guarded s u)
    (h : Probed u v base p) : Probed s v base p := by
  cases p with
  | localResult ok => exact ⟨h.1,g.trans h.2⟩
  | owned key len => exact ⟨h.1,h.2.1,h.2.2.1,g.toFrame.trans h.2.2.2⟩

def taggedPath (load : Word → Word) (a size : Word) (t : Tag) :=
  if size.toNat < t.minimum then (minimumCode t)
  else (minimumCode t) ++ fieldPath load a size t

theorem tagged_effect (s : State) (base : Word) (t : Tag)
    (pc : s.pc = base + BitVec.ofNat 64 (bodyOffset (some t)))
    (read : ∀ j : Nat, j+8 ≤ (s.readReg64 .x10).toNat → j%8 = 0 →
      s.mem.canRead (position s + BitVec.ofNat 64 j) 8 = true) :
    Probed s (runDecoded (taggedPath (s.mem.read64) (position s) (s.readReg64 .x10) t) s) base
      (probe (s.mem.read64) (position s) (s.readReg64 .x10).toNat t.value.toNat) := by
  obtain ⟨ip,r,sp,status,m⟩ := minimum_effect s base t pc
  have g := Guarded.of_regs status sp m r
  rw [t.check,taggedPath]
  by_cases small : (s.readReg64 .x10).toNat < t.minimum
  · rw [if_pos small] at ip
    rw [if_pos small,if_pos small]
    exact ⟨ip,g⟩
  rw [if_neg small] at ip
  rw [if_neg small,if_neg small,run_append]
  have h := fields_effect _ base t ip (by rw [g.size]; exact Nat.le_of_not_lt small) (by rw [g.size,g.memory,g.position]; exact read)
  rw [g.memory,g.position,g.size] at h
  exact Probed.before g h

end Discv5.Step.ARM64
