import ImportedProofs.Secp256k1Sign.WhoDerive
import ImportedProofs.Secp256k1Sign.WhoBranchARM64
import ImportedProofs.Secp256k1Sign.WhoNestedARM64
import Equal.Discv5DeriveKeysARM64

namespace Discv5.OnWhoareyou.ARM64.Derive

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open Crypto.Baseline (BorrowScope Authority CallAccess)
open Discv5.DeriveKeys.ARM64

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference

variable {i k : Input} {j : Nat} {s t u : State} {layout : DeriveKeys.ARM64.LinkLayout}

structure Args (i : Input) (j : Nat) (s : State) : Prop where
  pointers : buffers s = keyBuffers i j
  bytes : Material i j s.mem

theorem Args.input (a : Args i j s) : inputs s = derivation i j := by
  unfold inputs
  rw [a.pointers,a.bytes.input]

theorem Args.output (a : Args i j s) (returned : Completed s u) :
    Derived i j u.mem (u.readReg64 .x0) := by
  have result := returned.outcome
  rw [a.pointers] at result
  exact a.bytes.outcome result

structure Together (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr

theorem Args.public (a : Args i j s) (b : Args k j t) (cpu : Together s t)
    (h : HandshakePublic i k) (w : waiting i = some j)
    (ok : (publicKey (ephemeral i)).isSome = true) : DeriveKeys.ARM64.Public s t := by
  refine ⟨cpu.pc,cpu.stack,cpu.link,a.pointers.trans ((h.buffers j).trans b.pointers.symm),?_⟩
  rw [a.input,b.input]
  exact h.disclosure w ok

variable {g f : BorrowScope}

structure Entry (layout : DeriveKeys.ARM64.LinkLayout) (g : BorrowScope) (s : State) : Prop where
  resources : Resources layout s
  body : ResidentBody layout s
  text : Text.Resident layout s s.mem
  rights : ScopedPermissions g s.mem

structure Returned (layout : DeriveKeys.ARM64.LinkLayout) (g : BorrowScope)
    (i : Input) (j : Nat) (s u : State) (xs : List InstructionObservation) : Prop where
  path : FetchedTrace (DeriveKeys.ARM64.program s.pc layout) s xs u
  result : Completed s u
  access : ∀ e ∈ xs, CallAccess g (observedAccessEvent e)
  platform : SystemFrame s u
  data : Derived i j u.mem (u.readReg64 .x0)

theorem Entry.single (e : Entry layout g s) (a : Args i j s) (m : Sequence e.resources u) :
    Returned layout g i j s u m.events := by
  have path := m.embedded e.body
  exact ⟨path,m.completed,path.borrowed m.completed.live e.rights,m.platform e.text,a.output m.completed⟩

theorem pair (e : Entry layout g s) (d : Entry layout f t) (a : Args i j s) (b : Args k j t)
    (cpu : Together s t) (h : HandshakePublic i k) (w : waiting i = some j)
    (ok : (publicKey (ephemeral i)).isSome = true) :
    ∃ xs u v, Returned layout g i j s u xs ∧ Returned layout f k j t v xs ∧
      xs.length ≤ DeriveKeys.ARM64.limit := by
  obtain ⟨u,v,m,n,eq⟩ := e.resources.embedded_pair d.resources (a.public b cpu h w ok)
  exact ⟨_,u,v,e.single a m,eq.symm ▸ d.single b n,m.bound⟩

theorem branch {xs} (r : Returned layout g i j s u xs) (l : OnWhoareyou.ARM64.LinkLayout)
    (base : BitVec 64) (link : s.readReg64 .lr = base + 180) :
    runDecoded (block l (.test .derived)) u =
      u.setPC (base + if (DeriveKeys.reference (derivation i j)).isSome then 184 else 556) := by
  rw [derived_check l u base (r.result.pc.trans link),if_congr (show u.readReg64 .x0 = 0#64 ↔ _ from r.data.valid) rfl rfl]

end Discv5.OnWhoareyou.ARM64.Derive
