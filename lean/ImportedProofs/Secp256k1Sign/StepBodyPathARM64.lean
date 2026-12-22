import ImportedProofs.Secp256k1Sign.StepTaggedARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def bodyPath (load : Word → Word) (a size kind : Word) :=
  selector kind tags ++
    match picked kind tags with
    | some t => taggedPath load a size t
    | none => shellPath kind

theorem body_effect (s : State) (base : Word) (pc : s.pc = base+144)
    (read : ∀ j : Nat, j+8 ≤ (s.readReg64 .x10).toNat → j%8 = 0 →
      s.mem.canRead (position s + BitVec.ofNat 64 j) 8 = true) :
    Probed s (runDecoded (bodyPath (s.mem.read64) (position s) (s.readReg64 .x10) (s.readReg64 .x11)) s) base
      (probe (s.mem.read64) (position s) (s.readReg64 .x10).toNat (s.readReg64 .x11).toNat) := by
  obtain ⟨ip,r,sp,status,m⟩ := select_effect s base ordered pc
  have g := Guarded.of_regs status sp m r
  have rk : (runDecoded (selector (s.readReg64 .x11) tags) s).readReg64 .x11 = s.readReg64 .x11 := by
    exact congrArg (fun regs => regs.read 11) r
  rw [bodyPath,run_append]
  cases pick : picked (s.readReg64 .x11) tags with
  | some t =>
    rw [pick] at ip
    have h := tagged_effect _ base t ip (by rw [g.size,g.memory,g.position]; exact read)
    rw [g.memory,g.position,g.size] at h
    rw [← picked_value pick] at h
    exact Probed.before g h
  | none =>
    rw [pick] at ip
    rw [other_probe pick]
    have hs := shell_effect _ base ip
    rw [rk] at hs
    obtain ⟨p,r,sp,status,m⟩ := hs
    rw [g.size] at p
    refine ⟨?_,g.trans (Guarded.of_regs status sp m r)⟩
    simpa [and_assoc] using p

end Discv5.Step.ARM64
