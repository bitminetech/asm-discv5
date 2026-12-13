import ImportedProofs.Secp256k1PointAffine.RISCV64.PowerEntry

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op execute DataGrants observations scalar)
open Crypto.RISCV64.Linked (Loaded Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModPow.RISCV64 (move)
open Crypto.AES128CTR.RISCV64 (aesCall aes_call_effect)

def ProductSite.startOffset : ProductSite → Nat
  | .xProduct => 0x46
  | .xDecode => 0x52
  | .yProduct => 0x5e
  | .yDecode => 0x6e

def ProductSite.coordinate : ProductSite → Addr
  | .xProduct | .xDecode => 0
  | .yProduct | .yDecode => 32

def ProductSite.isDecode : ProductSite → Bool
  | .xProduct | .yProduct => false
  | .xDecode | .yDecode => true

def ProductSite.continueAt (site : ProductSite) (base : Addr) : Addr :=
  base + BitVec.ofNat 64 (site.branchOffset + 4)

def ProductSite.ops (site : ProductSite) : List Op := site.prepare ++ [site.call]

def ProductSite.callee (site : ProductSite) (s : CPU) : CPU := execute site.ops s

structure ProductCalled (site : ProductSite) (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = mulBase base
  link : t.reg 1 = site.continueAt base
  destination : t.reg 10 = s.reg 9 + site.coordinate
  lhs : t.reg 11 = (if site.isDecode then s.reg 9 else s.reg 18) + site.coordinate
  rhs : t.reg 12 = s.reg 2 + (if site.isDecode then 32 else 0)
  table : t.reg 13 = s.reg 27
  memory : t.mem = s.mem
  retained : ∀ r, r ≠ 1#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 →
    t.reg r = s.reg r

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem ProductSite.call_effect (site : ProductSite) {base : Addr} (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.startOffset) :
    ProductCalled site base s (site.callee s) := by
  cases site <;> constructor
  all_goals
    try
      intro r ra a0 a1 a2 a3
      have apart (q : Reg) (h : r ≠ q) : q.toNat ≠ r.toNat := by
        intro eq
        exact h (BitVec.eq_of_toNat_eq eq.symm)
      have n1 := apart 1 ra
      have n10 := apart 10 a0
      have n11 := apart 11 a1
      have n12 := apart 12 a2
      have n13 := apart 13 a3
      change 1 ≠ r.toNat at n1
      change 10 ≠ r.toNat at n10
      change 11 ≠ r.toNat at n11
      change 12 ≠ r.toNat at n12
      change 13 ≠ r.toNat at n13
    simp (config := {decide := true}) [pc, ProductSite.callee, ProductSite.ops, ProductSite.prepare,
      ProductSite.call, ProductSite.startOffset, ProductSite.branchOffset, ProductSite.continueAt,
      ProductSite.coordinate, ProductSite.isDecode, multiplyOffset, mulBase, execute, move, scalar,
      Op.step, Crypto.AES128CTR.RISCV64.Op.step, aesCall, aes_call_effect,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.reg, CPU.put,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_zero, BitVec.add_assoc, *]

private theorem check_product_base (base : Addr) (off : Nat) (ops : List Op) :
    checkFragment (familyAt base) .wrapper off ops = checkFragment (familyAt 0) .wrapper off ops := by
  induction ops generalizing off with
  | nil => rfl
  | cons head tail ih =>
    simp only [checkFragment, ih]
    rfl

set_option maxRecDepth 16000 in
private theorem checked_at_zero (site : ProductSite) :
    checkFragment (familyAt 0) .wrapper site.startOffset site.ops = true := by
  cases site
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem ProductSite.checked (site : ProductSite) {base : Addr} :
    checkFragment (familyAt base) .wrapper site.startOffset site.ops = true :=
  (check_product_base base site.startOffset site.ops).trans (checked_at_zero site)

theorem ProductSite.grants (site : ProductSite) (s : CPU) : DataGrants site.ops s := by
  apply plain_grants
  intro op hit t
  cases site <;> simp [ProductSite.ops, ProductSite.prepare] at hit
  all_goals rcases hit with h | h | h | h | h <;> subst op <;> rfl

theorem ProductSite.replay (site : ProductSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.startOffset)
    (image : Loaded (familyAt base) s.mem) (exec : CodeGrants instructions base s) :
    Replay (familyAt base) s (observations site.ops s) (site.callee s) :=
  fragment_replay site.checked pc image exec (site.grants s)

end Discv5.Imported.Secp256k1PointAffine.RISCV64
