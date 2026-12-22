import ImportedProofs.Secp256k1Sign.WhoDerive
import ImportedProofs.Secp256k1Sign.WhoBranchX86_64
import Equal.Discv5DeriveKeysX86_64

namespace Discv5.OnWhoareyou.X86_64.Derive

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Baseline (BorrowScope Authority CallAccess)
open Discv5.DeriveKeys.X86_64

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference

variable {i k : Input} {j : Nat} {s t u : Cpu} {layout : DeriveKeys.X86_64.LinkLayout}

structure Args (i : Input) (j : Nat) (s : Cpu) : Prop where
  pointers : buffers s = keyBuffers i j
  bytes : Material i j (byteView s.mem)

theorem Args.input (a : Args i j s) : inputs s = derivation i j := by
  unfold inputs
  rw [a.pointers,a.bytes.input]

theorem Args.output (a : Args i j s) (returned : Completed s u) :
    Derived i j (byteView u.mem) (u.regs.rax) := by
  have result := returned.outcome
  rw [a.pointers] at result
  exact a.bytes.outcome result

structure Together (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  link : DeriveKeys.X86_64.returnPC s = DeriveKeys.X86_64.returnPC t

theorem Args.public (a : Args i j s) (b : Args k j t) (cpu : Together s t)
    (h : HandshakePublic i k) (w : waiting i = some j)
    (ok : (publicKey (ephemeral i)).isSome = true) : DeriveKeys.X86_64.Public s t := by
  refine ⟨cpu.pc,cpu.stack,cpu.link,a.pointers.trans ((h.buffers j).trans b.pointers.symm),?_⟩
  rw [a.input,b.input]
  exact h.disclosure w ok

variable {g f : BorrowScope} {auth other : Authority}

structure Returned (layout : DeriveKeys.X86_64.LinkLayout) (g : BorrowScope) (auth : Authority)
    (i : Input) (j : Nat) (s u : Cpu) (xs : List InstructionObservation) : Prop where
  path : Safe layout s auth g s xs u
  result : Completed s u
  data : Derived i j (byteView u.mem) u.regs.rax

theorem pair (e : Wrapper layout s auth) (d : Wrapper layout t other)
    (left : ScopedAuthority g auth) (right : ScopedAuthority f other)
    (a : Args i j s) (b : Args k j t) (cpu : Together s t)
    (h : HandshakePublic i k) (w : waiting i = some j)
    (ok : (publicKey (ephemeral i)).isSome = true) :
    ∃ xs u v, Returned layout g auth i j s u xs ∧ Returned layout f other k j t v xs ∧
      xs.length ≤ DeriveKeys.X86_64.limit := by
  obtain ⟨u,⟨m⟩⟩ := e.toResources.sequence
  obtain ⟨v,⟨n⟩⟩ := d.toResources.sequence
  have eq := m.events_public n (a.public b cpu h w ok)
  refine ⟨_,u,v,⟨m.safe (w := e) left,m.completed,a.output m.completed⟩,?_,m.bound⟩
  rw [eq]
  exact ⟨n.safe (w := d) right,n.completed,b.output n.completed⟩

theorem branch {xs} (r : Returned layout g auth i j s u xs)
    (l : OnWhoareyou.X86_64.LinkLayout) (base : Val)
    (link : DeriveKeys.X86_64.returnPC s = base + 180) (target : canonical (base + 593) = true) :
    let t := execute (block l (.test .derived)) u
    t.rip = base + (if (DeriveKeys.reference (derivation i j)).isSome then 189 else 593) ∧
      t.ms = none ∧ t.regs = u.regs ∧ t.mem = u.mem ∧ t.flags.df = u.flags.df := by
  have next := derived_check l u base r.result.live (r.result.pc.trans link) target
  rw [if_congr r.data.valid rfl rfl] at next
  exact next

end Discv5.OnWhoareyou.X86_64.Derive
