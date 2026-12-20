import ImportedProofs.Secp256k1Sign.SupplierRISCV64
import ImportedProofs.Secp256k1Sign.WrapperInput
import ImportedProofs.Secp256k1Sign.WrapperRISCV64

namespace Discv5.Imported.Secp256k1Sign.Supplier.RISCV64
open Crypto.Secp256k1.Sign.RISCV64
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
attribute [local irreducible] expected Crypto.Secp256k1.Sign.reference IDSign.reference
variable {base}

def Ready (c : SailCall base) (x : IDSign.Input) :=
  AtSigner c.cpu.mem (c.cpu.reg 10) (c.cpu.reg 11) x

structure PublicAddresses (c d : SailCall base) : Prop where
  stack : c.cpu.reg 2 = d.cpu.reg 2
  key : c.cpu.reg 10 = d.cpu.reg 10
  hash : c.cpu.reg 11 = d.cpu.reg 11
  output : c.cpu.reg 12 = d.cpu.reg 12

theorem same_path (c d : SailCall base) (left : c.Environment) (right : d.Environment)
    (x y : IDSign.Input) (l : Ready c x) (r : Ready d y)
    (addresses : PublicAddresses c d)
    (released : status (IDSign.reference x) = status (IDSign.reference y)) :
    ∃ u v trace, c.Execution left trace u ∧ d.Execution right trace v ∧
      Answers c x u ∧ Answers d y v ∧ u.reg 10 = v.reg 10 := by
  have eq : (expected c.cpu).status = (expected d.cpu).status := by
    rw [expected, expected]
    exact signer_status l r released
  have same : PublicCall c.cpu d.cpu :=
    ⟨addresses.stack,addresses.key,addresses.hash,addresses.output,eq⟩
  obtain ⟨u,v,trace,p,q,ans,ans'⟩ := paired c d left right x y
    (AtSigner.bound l) (AtSigner.bound r) same
  refine ⟨u,v,trace,p,q,ans,ans',?_⟩
  rw [p.2.2.1.status,q.2.2.1.status,eq]

end Discv5.Imported.Secp256k1Sign.Supplier.RISCV64
