import Proofs.Discv5IDVerifyX86Supplier
import ImportedProofs.Secp256k1Sign.FetchX86_64

namespace Discv5.IDVerify.Supplier.X86_64
open Crypto.Secp256k1.Verify.X86_64
open Crypto.Baseline (BorrowScope Authority CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open X86 Crypto.X86_64
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
attribute [local irreducible] expected Crypto.Secp256k1.Verify.reference

open Discv5.IDSign.X86_64 (linked_pc field_pc)
open Crypto.Keccak256 (byteLength)

variable {base : Val} {a : Authority} {outer : BorrowScope} {s t : Cpu}
  {env : Environment outer} {tick : Nat} {events : List Event}

private theorem linked_fetch {ι : Type} {f : Crypto.X86_64.Linked.Family ι}
    {scope : BorrowScope}
    (held : ∀ j, ∀ k < byteLength (f.bytes j),
      scope.protected (f.address j + BitVec.ofNat 64 k))
    (ran : Crypto.X86_64.Linked.LinkedSchedule f a env tick s events t) :
    ∀ e ∈ events, scope.protected e.1 := by
  intro e member
  obtain ⟨j,k,inside,pc⟩ := linked_pc ran e member
  rw [pc]
  exact held j k inside

theorem fetch {scope : BorrowScope} (text : ProtectedCode base scope)
    (ran : Interleaved base a env tick s events t) :
    ∀ e ∈ events, scope.protected e.1 := by
  induction ran with
  | empty => simp
  | parent run => exact linked_fetch text.parent run
  | product run => exact linked_fetch text.product run
  | lift run => exact linked_fetch text.lift run
  | inverse run => exact linked_fetch text.inverse run
  | @field j _ _ _ _ run =>
    intro e member
    obtain ⟨i,inside,pc⟩ := field_pc run e member
    rw [pc]
    exact text.field j i inside
  | join _ _ left right =>
    intro e member
    exact (List.mem_append.mp member).elim (left e) (right e)

end Discv5.IDVerify.Supplier.X86_64
