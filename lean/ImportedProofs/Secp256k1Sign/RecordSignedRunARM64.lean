import ImportedProofs.Secp256k1Sign.RecordResumptionARM64
import ImportedProofs.Secp256k1Sign.RecordReleaseARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Observation)
variable {s t u : State} {xs : List RLPHeader.ARM64.Access}
    {ys : List RLPBytes.ARM64.Access} {events : List Observation}

variable {v : State}

variable {initial : State} {signer : State}

theorem Resumption.produce (h : Resumption base (statePtr initial) x sk m initial signer s)
    (ok : s.readReg64 .x0 = 0)
    (space : Space (statePtr initial) (workPtr initial))
    (header : HeaderWindow (statePtr initial) (workPtr initial) (listCall l base .record s))
    (raw : ∀ t xs, ListRun l base (statePtr initial) (workPtr initial) .record x s t xs →
      SignatureWindow (statePtr initial) (workPtr initial) (signatureCall l t))
    (loan : ∀ sig t u xs ys, ListRun l base (statePtr initial) (workPtr initial) .record x s t xs →
      Sealed l base (statePtr initial) (workPtr initial) x sk m sig t u ys →
      CopyLoan (scratchInput (workPtr initial)) (scratchOutput (workPtr initial)) (bodyCall l base .record u)) :
    ∃ sig t u v xs ys events, Produced l base (statePtr initial) (workPtr initial) x sk m sig s t u v xs ys events := by
  obtain ⟨pc,signed⟩ := h.success ok
  exact ARM64.produce signed pc h.top h.ptr h.count space header raw loan

theorem Resumption.finish (h : Resumption base (statePtr initial) x sk m initial signer s)
    (off : ∀ q, savedAt initial q → ¬Copy.ARM64.Within (statePtr initial + 184) 308 q)
    (run : Produced l base (statePtr initial) (workPtr initial) x sk m sig s t u v xs ys events)
    (write : v.mem.canWrite ((statePtr initial) + 184) 8 = true)
    (loan : (wire x sig).length ≤ 300 → CopyLoan ⟨(workPtr initial),2112⟩ ⟨(statePtr initial),2096⟩ (publishEntry l v)) :
    ∃ out trace, Publication l x sig v out trace ∧ ExitPoint base (statePtr initial) (workPtr initial) x sk m out ∧
      Saved initial out ∧ RecordWrite (statePtr initial) (workPtr initial) false s.mem out.mem := by
  obtain ⟨out,trace,pub,exit⟩ := run.finish write loan
  have update := run.final_update write pub
  exact ⟨out,trace,pub,exit,h.saved.record_write off update,update⟩

end Discv5.RecordBuild.ARM64
