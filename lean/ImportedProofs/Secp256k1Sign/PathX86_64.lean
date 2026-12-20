import ImportedProofs.Secp256k1Sign.SupplierX86_64
import ImportedProofs.Secp256k1Sign.WrapperInput
import ImportedProofs.Secp256k1Sign.WrapperX86_64

namespace Discv5.Imported.Secp256k1Sign.Supplier.X86_64
open Crypto.Secp256k1.Sign.X86_64
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
attribute [local irreducible] expected Crypto.Secp256k1.Sign.reference IDSign.reference
variable {fast os base}

def Ready (c : Call fast os base) (x : IDSign.Input) :=
  AtSigner (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rdi) (c.cpu.regs.get .rsi) x

structure PublicAddresses (c d : Call fast os base) : Prop where
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  key : c.cpu.regs.get .rdi = d.cpu.regs.get .rdi
  hash : c.cpu.regs.get .rsi = d.cpu.regs.get .rsi
  output : c.cpu.regs.get .rdx = d.cpu.regs.get .rdx

theorem same_path (c d : Call fast os base) (left : c.Environment) (right : d.Environment)
    (x y : IDSign.Input) (l : Ready c x) (r : Ready d y)
    (addresses : PublicAddresses c d)
    (released : status (IDSign.reference x) = status (IDSign.reference y)) :
    ∃ u v trace, c.Execution left trace u ∧ d.Execution right trace v ∧
      Answers c x u ∧ Answers d y v ∧ u.regs.get .rax = v.regs.get .rax := by
  have eq : (expected c.cpu).status = (expected d.cpu).status := by
    rw [expected, expected]
    exact signer_status l r released
  have same : PublicCall c.cpu d.cpu :=
    ⟨addresses.stack,addresses.key,addresses.hash,addresses.output,eq⟩
  obtain ⟨u,v,trace,p,q,ans,ans'⟩ := paired c d left right x y
    (AtSigner.bound l) (AtSigner.bound r) same
  refine ⟨u,v,trace,p,q,ans,ans',?_⟩
  rw [p.2.2.1.status,q.2.2.1.status,eq]

end Discv5.Imported.Secp256k1Sign.Supplier.X86_64
