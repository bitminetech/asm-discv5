import ImportedProofs.Secp256k1Sign.RecordSignInvocationRISCV64


namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open Discv5.IDSign.RISCV64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Copy.RISCV64 (Placement)

variable {s t : CPU} {n v : RegisterMachine} {layout : TranslatedMemory} {p : Placement}
    {env : Policy layout p} {tick : Nat} {seen : List Access}
    {c d : Nested (linkedAddress l + relative l .sign)}

open Crypto.Baseline (BorrowScope Authority Region)
open Crypto.HMACSHA256 (stackRegion regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Secp256k1.Sign.RISCV64 (borrowScope linkedText)
open Discv5.IDSign.RISCV64 (Loan)

structure Held (scope : BorrowScope) (state work addr : Address) : Prop where
  code : ∀ q, linkedText addr q → scope.protected q
  table : ∀ q, (literalRegion addr).Contains q → scope.protected q
  lower : ∀ q, (stackRegion work 2224).Contains q → scope.exclusive q
  upper : ∀ q, (workspaceRegion work).Contains q → scope.exclusive q
  input : ∀ q, (⟨state,2096⟩ : Region).Contains q → scope.exclusive q

variable {scope : BorrowScope}

theorem Held.live (h : Held scope state work base) (q : Address) (hit : liveAt state work q) : scope.protected q := by
  right
  rcases hit with left | right
  · exact h.input _ left
  · apply h.upper
    simp only [workspaceRegion,Discv5.Baseline.Region.Contains,Region.Contains] at right ⊢
    omega

theorem Held.protected {child : CPU} (h : Held scope state work base)
    (room : SignSpace state work 2224) (pos : SignPosition state work child)
    (q : Address) (hit : (borrowScope base child).protected q) : scope.protected q := by
  rcases hit with ((text | pool | key | digest) | scratch | out)
  · exact h.code q text
  · exact h.table q pool
  · rw [pos.key_eq] at key
    right
    apply h.input
    simp only [keyRegion,Region.Contains] at key ⊢
    omega
  · rw [pos.message_eq] at digest
    exact .inr (h.upper _ (room.message_inside _ digest))
  · rw [pos.private_window] at scratch
    exact .inr (h.lower _ (regionSlice_inside _ 0 2112 room.valid
      (by change 0 + 2112 ≤ 2224;decide) q scratch))
  · rw [pos.output_eq] at out
    exact .inr (h.upper _ (room.result_inside _ out))

theorem HashRun.launch (h : HashRun layout p l state work x s n env tick v t seen)
    (code : CallerCode l t)
    (data : StateInput m state x sk) (before : StateKept m s.mem state)
    (room : SignSpace state work 2224)
    (grants : SignGrant state work (linkedAddress l + relative l .sign) (signCall l t))
    (images : SignImages (linkedAddress l + relative l .sign) (signCall l t))
    (held : Held scope state work (linkedAddress l + relative l .sign))
    (rights : ScopedPermissions scope (signCall l t).mem) :
    ∃ c : Nested (linkedAddress l + relative l .sign),
      Issued l state work x sk m t c ∧ Loan c scope := by
  obtain ⟨pos,pc,back,_⟩ := h.sign_position code
  have link : (signCall l t).reg 1 &&& ~~~(1#64) = (signCall l t).reg 1 := by
    rw [back];cases l <;> decide +kernel
  have invocation := pos.invocation room grants images pc link
  let child : Nested (linkedAddress l + relative l .sign) :=
    ⟨(signCall l t),invocation,images.loaded⟩
  refine ⟨child,h.issue code data before rfl,⟨?_,rights⟩⟩
  exact held.protected room pos

end Discv5.RecordBuild.RISCV64
