import ImportedProofs.Secp256k1Sign.InitBadLocalRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

open Discv5.Reseed.RISCV64 (SamePermission projected_permissions projectedMemory)
variable {s t : CPU} {m n : RegisterMachine} {e : Edge} {r : Block} {xs : History} {ys : Callees}

open Crypto.Baseline (Region)

theorem Track.returned (h : Track s) (pos : At args s (site .publicKey))
    {k : KeyAccess plan.link args s} {tr}
    (run : KeyCall.Return k.key k.env config (t,n) tr) : Track t := by
  have inKey := h.key pos.pc
  have stack : k.key.cpu.reg 2 = 917504 := by rw [k.entered]; exact inKey.stack
  have dst : k.key.cpu.reg 11 = 917712 := by rw [k.entered]; exact inKey.dst
  have back : k.key.cpu.reg 1 = 2097216 := by rw [k.entered]; exact inKey.link
  apply track_end _ _ (.inl (run.ran.returned.trans back))
  · intro q
    have perm := run.post.permissions q
    rw [k.entered] at perm
    exact (inKey.perm q).trans perm
  · intro q hq
    unfold Slot at hq
    have away : ¬(KeyCall.fullStack k.key.cpu).Contains q := by
      rw [KeyCall.fullStack,stack]
      change ¬(916112 ≤ q.toNat ∧ q.toNat < 917504)
      omega
    have out : ¬(KeyCall.outputArea k.key.cpu).Contains q := by
      rw [KeyCall.outputArea,dst]
      change ¬(917712 ≤ q.toNat ∧ q.toNat < 917745)
      omega
    have keep : t.mem.cells q = k.key.cpu.mem.cells q := run.post.frame q away out
    rw [k.entered,invoke_memory] at keep
    rw [Arm64.Memory.rawPerm,keep]
    exact h.slots q hq

theorem Track.call (h : Track s) (pos : At args s (site e)) {ev}
    (run : Child tablePlan ordinary config s e m ev t n) : Track t := by
  have allowed := h.edge pos
  cases run with
  | zero g site _ zero proj =>
    rcases site with ⟨rfl,rfl⟩|⟨rfl,_⟩
    · have eq := h.stage pos.pc
      subst s
      exact track_zero (g := g) ⟨_,zero,proj,rfl⟩
    · rcases allowed with bad|bad <;> contradiction
  | derive k _ _ key => exact h.returned (k := k) pos key
  | entry _ site _ _ _ =>
    rcases site with rfl|rfl <;> rcases allowed with bad|bad <;> contradiction
  | copy _ site _ _ _ =>
    rcases site with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases allowed with bad|bad <;> contradiction
  | _ => rcases allowed with bad|bad <;> contradiction

theorem tracked (path : Trail boot xs ys s m) : Track s := by
  induction path with
  | start => exact track_initial
  | localStep _ loc localOnly _ _ _ _ ih => exact ih.step loc localOnly
  | call _ pos _ _ child _ _ ih => exact ih.call pos child

end Discv5.Init.RISCV64.Example
