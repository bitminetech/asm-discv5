import ImportedProofs.Secp256k1Sign.WhoDerive
import ImportedProofs.Secp256k1Sign.WhoBranchRISCV64
import Equal.Discv5DeriveKeysRISCV64

namespace Discv5.OnWhoareyou.RISCV64.Derive

open Crypto.RISCV64
open Crypto.Baseline (BorrowScope Authority CallAccess)
open Discv5.DeriveKeys.RISCV64

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference

variable {i k : Input} {j : Nat} {s t u : CPU} {layout : DeriveKeys.RISCV64.LinkLayout}

structure Args (i : Input) (j : Nat) (s : CPU) : Prop where
  pointers : buffers s = keyBuffers i j
  bytes : Material i j s.mem

theorem Args.input (a : Args i j s) : inputs s = derivation i j := by
  unfold inputs
  rw [a.pointers,a.bytes.input]

theorem Args.output (a : Args i j s) (returned : Completed s u) :
    Derived i j u.mem (u.reg 10) := by
  have result := returned.outcome
  rw [a.pointers] at result
  exact a.bytes.outcome result

structure Together (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  link : s.reg 1 = t.reg 1

theorem Args.public (a : Args i j s) (b : Args k j t) (cpu : Together s t)
    (h : HandshakePublic i k) (w : waiting i = some j)
    (ok : (publicKey (ephemeral i)).isSome = true) : DeriveKeys.RISCV64.Public s t := by
  refine ⟨cpu.pc,cpu.stack,cpu.link,a.pointers.trans ((h.buffers j).trans b.pointers.symm),?_⟩
  rw [a.input,b.input]
  exact h.disclosure w ok

open Crypto.RISCV64.SailPort
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {c d : Invocation layout} {env : c.Environment} {tick : Nat}
  {out : RegisterMachine} {log : Log}

/-- The child's virtual view can omit the caller's executable continuation.
The native Sail state retains the actual PC, RAM and peer writes. -/
structure Returned (c : Invocation layout) (env : c.Environment) (tick : Nat)
    (i : Input) (j : Nat) (out : RegisterMachine) (u : CPU) (log : Log) : Prop where
  path : c.Scheduled env tick log.steps out
  recorded : c.Recorded env tick log.steps out log
  live : Live c.world out u
  result : Completed c.cpu u
  data : Derived i j u.mem (u.reg 10)
  published : ∀ keys : SessionKeys, DeriveKeys.reference (derivation i j) = some keys →
    c.keys out = (DeriveKeys.encode keys).data.toList

theorem single (a : Args i j c.cpu) (env : c.Environment) (tick : Nat) :
    ∃ out u log, Returned c env tick i j out u log ∧ log.steps ≤ DeriveKeys.RISCV64.limit := by
  obtain ⟨steps,out,path,log,rec⟩ := c.complete env tick
  obtain ⟨u,done,live⟩ := c.returns path
  have eq := rec.2.1
  subst steps
  refine ⟨out,u,log,⟨path,rec,live,done,a.output done,?_⟩,c.bound path⟩
  intro keys ok
  apply c.published live done
  rw [a.input,ok]
  rfl

theorem pair (a : Args i j c.cpu) (b : Args k j d.cpu) (cpu : Together c.cpu d.cpu)
    (h : HandshakePublic i k) (w : waiting i = some j)
    (ok : (publicKey (ephemeral i)).isSome = true)
    (e : c.Environment) (f : d.Environment) (x y : Nat) :
    ∃ log out u other v, Returned c e x i j out u log ∧ Returned d f y k j other v log ∧
      log.steps ≤ DeriveKeys.RISCV64.limit := by
  obtain ⟨out,u,l,m,limit⟩ := single (c := c) a e x
  obtain ⟨other,v,r,n,_⟩ := single (c := d) b f y
  have eq := c.public d m.recorded n.recorded (a.public b cpu h w ok)
  exact ⟨l,out,u,other,v,m,eq.symm ▸ n,limit⟩

theorem branch (r : Returned c env tick i j out u log)
    (base : Addr) (link : c.cpu.reg 1 = base + 182) :
    derivedTest.step u =
      {u with pc := base + if (DeriveKeys.reference (derivation i j)).isSome then 186 else 510} := by
  have ok : u.reg 10#5 = 0#64 ↔ (DeriveKeys.reference (derivation i j)).isSome = true :=
    r.data.valid
  rw [derived_check u base (r.result.pc.trans link),if_congr ok rfl rfl]

end Discv5.OnWhoareyou.RISCV64.Derive
