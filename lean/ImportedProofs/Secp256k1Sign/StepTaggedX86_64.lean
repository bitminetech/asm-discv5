import ImportedProofs.Secp256k1Sign.StepFieldPathX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

theorem Guarded.of_regs {s t : Cpu} (on : t.ms = none) (df : t.flags.df = s.flags.df)
    (m : t.mem = s.mem) (r : t.regs = s.regs) : Guarded s t := by
  refine ⟨⟨on,df,m,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> rw [r]

theorem Probed.before {s u v : Cpu} {base : Word} {p : Probe} (g : Guarded s u)
    (h : Probed u v base p) : Probed s v base p := by
  cases p with
  | localResult ok => exact ⟨h.1,g.trans h.2⟩
  | owned key len => exact ⟨h.1,h.2.1,h.2.2.1,g.toFrame.trans h.2.2.2⟩

def taggedPath (load : Word → Word) (a size : Word) (t : Tag) :=
  if size.toNat < t.minimum then (minimumCode t)
  else (minimumCode t) ++ fieldPath load a size t

theorem tagged_effect (s : Cpu) (base : Word) (t : Tag)
    (pc : s.rip = base + BitVec.ofNat 64 (bodyOffset (some t)))
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (ok : canonical (base+478) = true)
    (port : canonical (base+314) = true) :
    Probed s (execute (taggedPath (s.mem.readSize .q) (position s) (s.regs.rdx) t) s) base
      (probe (s.mem.readSize .q) (position s) (s.regs.rdx).toNat t.value.toNat) := by
  obtain ⟨ip,r,on,df,m⟩ := minimum_effect s base t pc live bad
  have g := Guarded.of_regs on df m r
  rw [t.check,taggedPath]
  by_cases small : (s.regs.rdx).toNat < t.minimum
  · rw [if_pos small] at ip
    rw [if_pos small,if_pos small]
    exact ⟨ip,g⟩
  rw [if_neg small] at ip
  rw [if_neg small,if_neg small,execute_append]
  have h := fields_effect _ base t ip (by rw [g.size]; exact Nat.le_of_not_lt small) g.live bad ok port
  rw [g.memory,g.position,g.size] at h
  exact Probed.before g h

end Discv5.Step.X86_64
