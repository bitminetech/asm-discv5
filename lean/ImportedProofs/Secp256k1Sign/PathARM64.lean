import ImportedProofs.Secp256k1Sign.SupplierARM64
import ImportedProofs.Secp256k1Sign.WrapperInput
import ImportedProofs.Secp256k1Sign.WrapperARM64

namespace Discv5.Imported.Secp256k1Sign.Supplier.ARM64
open Crypto.Secp256k1.Sign.ARM64
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
attribute [local irreducible] expected Crypto.Secp256k1.Sign.reference IDSign.reference
variable {fast os base}

def Ready (c : Call fast os base) (x : IDSign.Input) :=
  AtSigner c.cpu.mem (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x1) x

structure PublicAddresses (c d : Call fast os base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  key : c.cpu.readReg64 .x0 = d.cpu.readReg64 .x0
  hash : c.cpu.readReg64 .x1 = d.cpu.readReg64 .x1
  output : c.cpu.readReg64 .x2 = d.cpu.readReg64 .x2
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr

theorem same_path (c d : Call fast os base) (left : c.Environment) (right : d.Environment)
    (x y : IDSign.Input) (l : Ready c x) (r : Ready d y)
    (addresses : PublicAddresses c d)
    (released : status (IDSign.reference x) = status (IDSign.reference y)) :
    ∃ u v trace, c.Execution left trace u ∧ d.Execution right trace v ∧
      Answers c x u ∧ Answers d y v ∧ u.cpu.readReg64 .x0 = v.cpu.readReg64 .x0 := by
  have eq : (expected c.cpu).status = (expected d.cpu).status := by
    rw [expected, expected]
    exact signer_status l r released
  have same : PublicCall c.cpu d.cpu :=
    ⟨addresses.stack,addresses.key,addresses.hash,addresses.output,addresses.link,eq⟩
  obtain ⟨u,v,trace,p,q,ans,ans'⟩ := paired c d left right x y
    (AtSigner.bound l) (AtSigner.bound r) same
  refine ⟨u,v,trace,p,q,ans,ans',?_⟩
  rw [p.2.2.1.1.status,q.2.2.1.1.status,eq]

end Discv5.Imported.Secp256k1Sign.Supplier.ARM64
