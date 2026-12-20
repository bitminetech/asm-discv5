import ImportedProofs.Secp256k1Sign.RecordSignInvocationX86_64
import ImportedProofs.Secp256k1Sign.NestedX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open Discv5.IDSign.X86_64 (Nested PublicAddresses)
set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk sk' : Vector UInt8 32}
    {m m' : Arm64.Memory}

open X86
open Crypto.X86_64 (byteView Event)
open Crypto.ChaCha20.X86_64 (execute)
variable {s t : Cpu} {a : Crypto.Baseline.Authority} {sha keccak : Address} {sh kw : UInt32} {seen : List Event}
    {fast os} {c d : Nested fast os (base + BitVec.ofInt 64 (targetOffset l .sign))}

open Crypto.Baseline (BorrowScope Authority Region)
open Crypto.HMACSHA256 (stackRegion regionSlice_inside regionSlice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Secp256k1.Sign.X86_64 (borrowScope linkedText returnSlot)
open Discv5.IDSign.X86_64 (Loan TextBounds)

structure Held (scope : BorrowScope) (state work addr : Address) : Prop where
  code : ∀ q, linkedText false .linux addr q → scope.protected q
  table : ∀ q, (literalRegion addr).Contains q → scope.protected q
  lower : ∀ q, (stackRegion work 1992).Contains q → scope.exclusive q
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

theorem Held.protected {child : Cpu} (h : Held scope state work base)
    (room : SignSpace state work 1992) (pos : SignPosition state work child)
    (q : Address) (hit : (borrowScope false .linux base child).protected q) : scope.protected q := by
  rcases hit with ((text | pool | link | key | digest) | scratch | out)
  · exact h.code q text
  · exact h.table q pool
  · have slot : returnSlot child = regionSlice (stackRegion work 1992) 1984 8 := by
      simp only [returnSlot,regionSlice,stackRegion,pos.top]
      congr 1
      bv_omega
    rw [slot] at link
    exact .inr (h.lower _ (regionSlice_inside _ 1984 8 room.valid (by change 1984+8 ≤ 1992;decide) q link))
  · rw [pos.key_eq] at key
    right
    apply h.input
    simp only [keyRegion,Region.Contains] at key ⊢
    omega
  · rw [pos.message_eq] at digest
    exact .inr (h.upper _ (room.message_inside _ digest))
  · rw [pos.private_window] at scratch
    exact .inr (h.lower _ (regionSlice_inside _ 0 1984 room.valid
      (by change 0 + 1984 ≤ 1992;decide) q scratch))
  · rw [pos.output_eq] at out
    exact .inr (h.upper _ (room.result_inside _ out))

theorem HashRun.launch {authority : Authority} (h : HashRun a l base state work sha keccak sh kw x s t seen)
    (data : StateInput m state x sk) (before : StateKept m (byteView s.mem) state)
    (room : SignSpace state work 1992)
    (slot : ReturnSpace state work work) (link : canonical (base + 211) = true)
    (bounds : TextBounds (base + BitVec.ofInt 64 (targetOffset l .sign)))
    (grants : SignGrant authority state work (base + BitVec.ofInt 64 (targetOffset l .sign)) (signCall l base t))
    (images : SignImages authority (base + BitVec.ofInt 64 (targetOffset l .sign)) (signCall l base t))
    (held : Held scope state work (base + BitVec.ofInt 64 (targetOffset l .sign)))
    (rights : ScopedAuthority scope authority) :
    ∃ c : Nested false .linux (base + BitVec.ofInt 64 (targetOffset l .sign)),
      Issued l base state work x sk m t c ∧ Loan c scope ∧ c.authority = authority := by
  obtain ⟨pos,pc,live,forward,back⟩ := h.sign_position
  have invocation := pos.invocation room grants images pc live (by rw [back];exact link) forward
  let child : Nested false .linux (base + BitVec.ofInt 64 (targetOffset l .sign)) :=
    ⟨(signCall l base t),authority,invocation,bounds.text _⟩
  refine ⟨child,h.issue data before (by rw [h.stack];exact slot) rfl,⟨?_,rights⟩,rfl⟩
  exact held.protected room pos

end Discv5.RecordBuild.X86_64
