import ImportedProofs.Secp256k1Sign.StepTaggedX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def bodyPath (load : Word → Word) (a size kind : Word) :=
  selector kind tags ++
    match picked kind tags with
    | some t => taggedPath load a size t
    | none => shellPath kind

theorem body_effect (s : Cpu) (base : Word) (pc : s.rip = base+144)
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (ok : canonical (base+478) = true)
    (port : canonical (base+314) = true) (safe : Destinations base) :
    Probed s (execute (bodyPath (s.mem.readSize .q) (position s) (s.regs.rdx) (s.regs.rcx)) s) base
      (probe (s.mem.readSize .q) (position s) (s.regs.rdx).toNat (s.regs.rcx).toNat) := by
  obtain ⟨ip,r,on,df,m⟩ := select_effect s base live safe ordered pc
  have g := Guarded.of_regs on df m r
  have rk : (execute (selector (s.regs.rcx) tags) s).regs.rcx = s.regs.rcx := by
    rw [r]
  rw [bodyPath,execute_append]
  cases pick : picked (s.regs.rcx) tags with
  | some t =>
    rw [pick] at ip
    have h := tagged_effect _ base t ip g.live bad ok port
    rw [g.memory,g.position,g.size] at h
    rw [← picked_value pick] at h
    exact Probed.before g h
  | none =>
    rw [pick] at ip
    rw [other_probe pick]
    have hs := shell_effect _ base ip g.live bad
    rw [rk] at hs
    obtain ⟨p,r,on,df,m⟩ := hs
    rw [g.size] at p
    refine ⟨?_,g.trans (Guarded.of_regs on df m r)⟩
    simpa [and_assoc] using p

end Discv5.Step.X86_64
