import ImportedProofs.Secp256k1Sign.RecordLeafPlatformARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


open Crypto.HMACSHA256.ARM64 (FinishPlatform)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open Discv5.IDSign.ARM64 (system_platform copy_kept)
open Discv5.IDVerify.ARM64 (wrapper_platform)

variable {s t u : State} {l : LinkLayout} {base state work : Address} {x : Input} {sk : Vector UInt8 32}

theorem ListRun.platform {kind xs} (h : ListRun l base state work kind x s t xs) :
    FinishPlatform s t := by
  have prep := system_platform (wrapper_platform s (listArgs kind) (by cases kind <;> decide +kernel))
  exact (header_platform h.done.restored.2.2.2).trans ((child_platform l base kind.edge _).trans prep)

theorem AppendRun.platform {kind sig xs} (h : AppendRun l base state work kind x sig s t xs) :
    FinishPlatform s t := by
  have prep := system_platform (wrapper_platform s copyArgs (by decide +kernel))
  exact h.transfer.platform.trans ((child_platform l base kind.bodyEdge _).trans prep)

theorem HashRun.platform {copy sha keccak words seen}
    (h : HashRun l base state work copy sha keccak words x s t seen) : FinishPlatform s t := by
  have abi := (_root_.ARM64.discv5_hash.equal.abi _ _ _ _ _ _ _ _ h.entry h.run).2
  have sys : SystemFrame (digestCall l s) t := by
    refine ⟨?_,abi.vectors,abi.fpsr,abi.threadPointer⟩
    intro reg keep
    have eq : reg = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp keep)
    subst reg
    exact congrFun abi.nonvolatile ⟨0,by decide⟩
  exact (system_platform sys).trans (branch_platform l .digest digestArgs s (by decide +kernel))

theorem Front.platform {link scope a fpcr i v e c}
    (h : Front l link scope a fpcr i x sk s t u v e c) : FinishPlatform i c.cpu := by
  have prep : FinishPlatform v c.cpu := by
    rw [h.signer.issued.call]
    exact branch_platform l .sign signArgs v (by decide +kernel)
  exact prep.trans (h.digestRun.platform.trans (h.contentRun.body.platform.trans
    (h.contentRun.header.platform.trans h.payloadRun.platform)))

theorem Produced.platform {m sig v xs ys events}
    (h : Produced l base state work x sk m sig s t u v xs ys events) : FinishPlatform s v := by
  have encoded := bytes_platform h.sealedRun.called.done.restored.2.2.2
  exact h.copy.platform.trans (encoded.trans
    ((branch_platform l .signature signatureArgs t (by decide +kernel)).trans h.header.platform))

theorem Publication.platform {sig events} (h : Publication l x sig s t events) :
    FinishPlatform s t := by
  have before := system_platform (wrapper_platform s recordGuard (by decide +kernel))
  cases h with
  | reject => exact before
  | @release out _ _ copy =>
    have zero : FinishPlatform out (succeeded out) := ⟨rfl,fun _ _ _ => rfl,rfl,rfl⟩
    exact zero.trans (copy.platform.trans
      ((branch_platform l .publish publishArgs _ (by decide +kernel)).trans before))

theorem RecordTail.platform {m events} (h : RecordTail l base state work x sk m s t events) :
    FinishPlatform s t := by
  cases h with
  | failed => exact ⟨rfl,fun _ _ _ => rfl,rfl,rfl⟩
  | built _ run _ pub => exact pub.platform.trans run.platform

theorem status_platform (s : State) : FinishPlatform s (afterSign s) := by
  apply system_platform
  apply wrapper_platform
  unfold statusOps
  split <;> decide +kernel

theorem Execution.platform {link scope a fpcr} {env : BorrowEnvironment scope (fun _ => True)}
    {tick seqBytes fields more}
    (h : Execution l link a fpcr s x sk env tick t seqBytes fields more) :
    FinishPlatform s (runDecoded leave t) := by
  have exit := system_platform (wrapper_platform t leave (by decide +kernel))
  cases h with
  | decline _ first _ => exact exit.trans first.platform
  | signed front _ _ sign _ tail _ _ =>
    exact exit.trans (tail.platform.trans ((status_platform _).trans
      (sign.2.1.platform.trans front.platform)))

end Discv5.RecordBuild.ARM64
