import ImportedProofs.Secp256k1Sign.RecordSignInvocationARM64


namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Discv5.IDSign.ARM64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open Arm64 Crypto.ARM64.Imported
open Discv5.Hash.ARM64 (CallWords CallTrace)
variable {s t : State} {copy sha keccak : Address} {calls : CallWords} {seen : CallTrace}
    {fast os} {c d : Nested fast os (target l base .sign)}

open Crypto.Baseline (BorrowScope Authority Region)
open Crypto.HMACSHA256 (stackRegion regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Secp256k1.Sign.ARM64 (borrowScope linkedText)
open Discv5.IDSign.ARM64 (Loan)

structure Held (scope : BorrowScope) (state work addr : Address) : Prop where
  code : ∀ q, linkedText false .linux addr q → scope.protected q
  table : ∀ q, (literalRegion addr).Contains q → scope.protected q
  lower : ∀ q, (stackRegion work 2032).Contains q → scope.exclusive q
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

theorem Held.protected {child : State} (h : Held scope state work base)
    (room : SignSpace state work 2032) (pos : SignPosition state work child)
    (q : Address) (hit : (borrowScope false .linux base child).protected q) : scope.protected q := by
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
    exact .inr (h.lower _ (regionSlice_inside _ 0 2032 room.valid
      (by change 0 + 2032 ≤ 2032;decide) q scratch))
  · rw [pos.output_eq] at out
    exact .inr (h.upper _ (room.result_inside _ out))

theorem HashRun.launch {authority : Authority} (h : HashRun l base state work copy sha keccak calls x s t seen)
    (data : StateInput m state x sk) (before : StateKept m s.mem state)
    (room : SignSpace state work 2032)
    (grants : SignGrant state work (target l base .sign) (signCall l t))
    (images : SignImages authority (target l base .sign) (signCall l t))
    (held : Held scope state work (target l base .sign))
    (rights : ScopedPermissions scope (signCall l t).mem) (fpcr : BitVec 32) :
    ∃ c : Nested false .linux (target l base .sign),
      Issued l base state work x sk m t c ∧ Loan c scope ∧ c.fpcr = fpcr ∧ c.authority = authority := by
  obtain ⟨pos,pc,live,_⟩ := h.sign_position
  have invocation := pos.invocation room grants images pc live
  let child : Nested false .linux (target l base .sign) :=
    ⟨(signCall l t),authority,fpcr,invocation⟩
  refine ⟨child,h.issue data before rfl,⟨?_,rights⟩,rfl,rfl⟩
  exact held.protected room pos

end Discv5.RecordBuild.ARM64
