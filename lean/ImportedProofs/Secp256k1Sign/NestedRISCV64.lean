import ImportedProofs.Secp256k1Sign.InvocationRISCV64
import ImportedProofs.Secp256k1Sign.LinuxPair

namespace Discv5.IDSign.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.Secp256k1.Sign.RISCV64 (borrowScope linkedText destination)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions EntrySailText shaAddress)
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager)
set_option maxRecDepth 34000
set_option maxHeartbeats 5100000

structure Held (scope : BorrowScope) (s : CPU) (base : Addr) : Prop where
  images : ∀ p, residentByte base p → scope.protected p
  key : ∀ p, (callerKey s).Contains p → scope.protected p
  privateStack : ∀ p, (stack s).Contains p → scope.exclusive p
  signature : ∀ p, (output s).Contains p → scope.exclusive p
  grants : ScopedPermissions scope s.mem

structure SignText (base : Addr) (s : CPU) : Prop where
  placement : Linux.LinuxText base s
  digest : EntrySailText (base + destination .mac) s
  immutable : ∀ p, linkedText base p → ((s.mem.perm p).w && !(s.mem.perm p).x) = false

variable {linked : LinkLayout} {s child : CPU} {scope : BorrowScope} {base : Addr}

theorem Site.protected_bytes (h : Site linked s child) (held : Held scope s base)
    (p : Addr) (seen : (borrowScope base child).protected p) : scope.protected p := by
  rcases seen with ((text | pool | key | digest) | scratch | result)
  · exact held.images p (.inl text)
  · exact held.images p (.inr pool)
  · rw [h.key_eq] at key
    exact held.key p key
  · exact .inr (held.privateStack _ (h.digest_inside p digest))
  · rw [h.private_window] at scratch
    exact .inr (held.privateStack _ (regionSlice_inside _ 0 2112 h.entry.stackRead.valid
      (by change 0 + 2112 ≤ 2416; decide) p scratch))
  · rw [h.output_eq] at result
    exact .inr (held.signature p result)

theorem SignText.live (text : SignText base s) (assets : SignImages s base)
    (perm : SamePermission s child) (mem : ImageMemory base s child) :
    Linux.Live base child := by
  have exec (p : Addr) (n : Nat) (initial : s.mem.canExec p n = true) : child.mem.canExec p n = true := by
    apply (allPerm_true_iff child.mem (·.x) p n).mpr
    intro i hi
    rw [← perm]
    exact (allPerm_true_iff s.mem (·.x) p n).mp initial i hi
  refine ⟨Site.images assets mem,?_,⟨?_,?_,exec _ _ text.digest.shaExec,
    fun r family => exec _ _ (text.digest.localExec r family),?_⟩,?_⟩
  · intro j active
    exact (assets.scalar child mem).code j (by obtain ⟨b,h⟩ := active; rw [h]; simp)
  · intro i hi
    exact (mem.image _ (.inl (.inl (.inl (caller_region_contains_offset
      (callerImage (shaAddress (base + destination .mac))) text.placement.shaFits i hi))))).trans
      (text.digest.shaLoaded i hi)
  · intro i hi
    simpa only [← perm _] using text.digest.shaReadOnly i hi
  · intro r family j
    exact (mem.image _ (.inl (.inr (.inl ⟨r,family,r.image.size + j.val,by omega,rfl⟩)))).trans
      (text.digest.suffix r family j)
  · intro p hp
    rw [← perm p]; exact text.immutable p hp

theorem Site.nested (h : Site linked s child) (assets : SignImages s (signAddress linked))
    (held : Held scope s (signAddress linked)) (mem : ImageMemory (signAddress linked) s child)
    (eager : KeepsEager s.mem child.mem) :
    ∃ c : Nested (signAddress linked), c.cpu = child ∧ Loan c scope :=
  ⟨⟨child,h.invocation assets mem eager,Site.images assets mem⟩,rfl,h.protected_bytes held,
    held.grants.preserved (fun p => (h.permissions p).symm)⟩

end Discv5.IDSign.RISCV64
