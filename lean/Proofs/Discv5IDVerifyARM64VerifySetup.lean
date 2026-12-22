import Proofs.Discv5IDVerifyARM64SupplierFirst
import Proofs.Discv5IDVerifyARM64Input
import Proofs.Discv5IDVerifyARM64Return

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.AES128GCMAE.ARM64 (Readable)

namespace Verifier
export Discv5.IDVerify.Supplier.ARM64 (Image images required)
end Verifier

abbrev VerifyTable := Discv5.IDVerify.Supplier.ARM64.Table
abbrev verifyBound := Crypto.Secp256k1.Verify.ARM64.stepBound

structure VerifyLinked (layout : LinkLayout) (s : State) : Prop where
  code : ∀ r, Verifier.required r → (Verifier.images (verifyAddress s.pc layout) r).CodeLoaded s.mem
  aligned : (verifyAddress s.pc layout).toNat % 8 = 0
  grant : Readable s.mem (verifyImage layout s)
  table : VerifyTable s.mem (verifyAddress s.pc layout)
  separate : (stack s).Disjoint (verifyImage layout s)
  outputCode : (output s).Disjoint (verifyImage layout s)
  outputKey : (output s).Disjoint (callerKey s)
  outputSignature : (output s).Disjoint (callerSignature s)
  outputWrapper : (output s).Disjoint (wrapperCode s)
  continuationOutside : ¬ (verifyImage layout s).Contains (s.pc + 0x94#64)
  keyAligned : (callerKey s).base.toNat % 8 = 0
  resultAligned : (output s).base.toNat % 8 = 0

theorem VerifyLinked.loader {layout : LinkLayout} {s : State} (h : VerifyLinked layout s) :
    Discv5.IDVerify.Supplier.ARM64.Loader layout s :=
  ⟨h.code,h.grant,h.aligned,h.separate,h.outputKey,h.outputSignature,h.keyAligned,h.resultAligned⟩

end Discv5.IDVerify.ARM64
