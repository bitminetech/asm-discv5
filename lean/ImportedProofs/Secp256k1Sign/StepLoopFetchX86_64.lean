import ImportedProofs.Secp256k1Sign.StepDispatchX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Crypto.Poly1305.X86_64 (DataGrants)

variable {s : Cpu} {b : Stream} {p n : Nat} {es : List Event}
  {base : Word} {l : LinkLayout} {A : Crypto.Baseline.Authority}

theorem loop_fetch (pc : s.rip = base+610) (cur : Cursor s.mem.read (position s) (limit s) b p n es)
    (live : s.ms = none) (target : canonical (base+692) = true)
    (code : Installed l A.executable base s) (sep : ∀ p, A.executable p → ¬A.writable p)
    (data : DataGrants A loopCode s) :
    let t := execute loopCode s
    Run l A.executable base s loopCode t ∧ (∃ events, Replay A s loopCode events t) ∧
      Installed l A.executable base t ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧
      Cursor t.mem.read (position t) (limit t) b p n es ∧
      t.rip = base + (if es = [] then 692 else 616) := by
  intro t
  obtain ⟨ip,on,mem,df,regs⟩ := loop_effect s base pc live target
  have r : Run l A.executable base s loopCode t := ⟨code,loop_fragment l pc on,rfl⟩
  obtain ⟨tr,loaded⟩ := r.replay A rfl sep data
  refine ⟨r,tr,loaded,on,df,regs,mem,?_,?_⟩
  · rw [position,limit,mem,regs]
    exact cur
  · change t.rip = base + (if es = [] then 692 else 616)
    have test : limit s ≤ s.regs.r15 ↔ es = [] := cur.done
    simp only [test] at ip
    exact ip

end Discv5.Step.X86_64
