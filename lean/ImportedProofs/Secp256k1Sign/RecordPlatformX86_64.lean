import ImportedProofs.Secp256k1Sign.RecordLeafPlatformX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


open Crypto.X86_64 (platformState)
open Crypto.X86_64.SHA (stablePlatform)

variable {s t u : Cpu} {l : LinkLayout} {base state work : Val} {x : Input} {sk : Vector UInt8 32}

theorem ListRun.platform {a kind xs} (h : ListRun a l base state work kind x s t xs) :
    stablePlatform t = stablePlatform s := by
  have eq := congrArg stablePlatform h.done.restored.2.2.2.symm
  change stablePlatform t = stablePlatform (execute (listArgs kind) s) at eq
  exact eq.trans (local_platform _ _ (by cases kind <;> decide +kernel))

theorem AppendRun.platform {g kind sig xs} (h : AppendRun g l base state work kind x sig s t xs) :
    stablePlatform t = stablePlatform s := by
  exact h.transfer.platform.trans (local_platform bodyArgs s (by decide +kernel))

theorem HashRun.platform {a sha keccak sh kw seen}
    (h : HashRun a l base state work sha keccak sh kw x s t seen) : stablePlatform t = stablePlatform s := by
  have abi := (_root_.X86_64.discv5_hash.equal.abi _ _ _ _ _ _ _ _ _ _ h.entry h.run).2.2.2
  have eq : stablePlatform t = stablePlatform (digestCall l base s) :=
    congrArg (fun z => (z.1,z.2.1,z.2.2.2)) abi
  exact eq.trans (local_platform digestArgs s (by decide +kernel))

theorem Front.platform {link scope a i v e c}
    (h : Front l link scope a i x sk s t u v e c) : stablePlatform c.cpu = stablePlatform i := by
  have prep : stablePlatform c.cpu = stablePlatform v := by
    rw [h.signer.issued.call]
    exact local_platform signArgs v (by decide +kernel)
  obtain ⟨_,hashed,_⟩ := h.digestRun
  exact prep.trans (hashed.platform.trans (h.contentRun.body.platform.trans
    (h.contentRun.header.platform.trans h.payloadRun.platform)))

theorem Produced.platform {a b g m sig v xs ys events}
    (h : Produced a b g l base state work x sk m sig s t u v xs ys events) : stablePlatform v = stablePlatform s := by
  have eq := congrArg stablePlatform h.sealedRun.called.done.restored.2.2.2.symm
  change stablePlatform u = stablePlatform (execute signatureArgs t) at eq
  exact h.copy.platform.trans (eq.trans
    ((local_platform signatureArgs t (by decide +kernel)).trans h.header.platform))

theorem Publication.platform {g sig events} (h : Publication g l base x sig s t events) :
    stablePlatform t = stablePlatform s := by
  have before := local_platform recordGuard s (by decide +kernel)
  cases h with
  | reject => exact before
  | @release out _ _ copy =>
    have zero : stablePlatform (step successOp out) = stablePlatform out :=
      local_platform [successOp] out (by decide +kernel)
    exact zero.trans (copy.platform.trans
      ((local_platform publishArgs (execute recordGuard s) (by decide +kernel)).trans before))

theorem RecordTail.platform {a b g m events} (h : RecordTail a b g l base state work x sk m s t events) :
    stablePlatform t = stablePlatform s := by
  cases h with
  | failed => rfl
  | built _ run pub => exact pub.platform.trans run.platform

theorem status_platform (s : Cpu) : stablePlatform (afterSign s) = stablePlatform s := by
  apply local_platform
  unfold statusOps normalize
  split <;> decide +kernel

theorem Execution.platform {link scope a} {env : Environment scope} {tick seqBytes fields more}
    (h : Execution l link a s x sk env tick t seqBytes fields more) :
    stablePlatform (execute leave t) = stablePlatform s := by
  have exit := local_platform leave t (by decide +kernel)
  cases h with
  | decline _ first _ => exact exit.trans first.platform
  | signed front sign _ tail _ _ =>
    exact exit.trans (tail.platform.trans ((status_platform _).trans
      (sign.2.1.platform.trans front.platform)))

end Discv5.RecordBuild.X86_64
