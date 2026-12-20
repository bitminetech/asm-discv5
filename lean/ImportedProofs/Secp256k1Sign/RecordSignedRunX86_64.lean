import ImportedProofs.Secp256k1Sign.RecordResumptionX86_64
import ImportedProofs.Secp256k1Sign.RecordReleaseX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64 (Grants Observation)
variable {s t u : Cpu} {xs : List RLPHeader.X86_64.Access}
    {ys : List RLPBytes.X86_64.Access} {a : RLPHeader.X86_64.Authority}
    {b : RLPBytes.X86_64.Authority} {g : Grants}

variable {v : Cpu} {events : List Observation}

variable {initial : Cpu} {signer : Cpu}

theorem Resumption.produce (h : Resumption base (statePtr initial) x sk m initial signer s)
    (ok : s.regs.rax = 0)
    (space : Space (statePtr initial) (workPtr initial)) (slot : ReturnSpace (statePtr initial) (workPtr initial) (workPtr initial))
    (header : HeaderWindow a (statePtr initial) (workPtr initial) (listCall l base .record s))
    (raw : ∀ t xs, ListRun a l base (statePtr initial) (workPtr initial) .record x s t xs →
      SignatureWindow b (statePtr initial) (workPtr initial) (signatureCall l base t))
    (loan : ∀ sig t u xs ys, ListRun a l base (statePtr initial) (workPtr initial) .record x s t xs →
      Sealed b l base (statePtr initial) (workPtr initial) x sk m sig t u ys →
      CopyLoan g (scratchInput (workPtr initial)) (scratchOutput (workPtr initial)) (bodyCall l base .record u)) :
    ∃ sig t u v xs ys events, Produced a b g l base (statePtr initial) (workPtr initial) x sk m sig s t u v xs ys events := by
  obtain ⟨pc,signed⟩ := h.success ok
  exact X86_64.produce signed pc h.top h.live h.ptr h.count space slot header raw loan

theorem Resumption.finish (h : Resumption base (statePtr initial) x sk m initial signer s)
    (off : ∀ q, savedAt initial q → ¬Copy.ARM64.Within (statePtr initial + 184) 308 q)
    (run : Produced a b g l base (statePtr initial) (workPtr initial) x sk m sig s t u v xs ys events)
    (target : canonical (base + 327) = true) (slot : ReturnSpace (statePtr initial) (workPtr initial) (workPtr initial))
    (loan : (wire x sig).length ≤ 300 → CopyLoan g ⟨(workPtr initial),2112⟩ ⟨(statePtr initial),2096⟩ (publishEntry l base (execute recordGuard v))) :
    ∃ out trace, Publication g l base x sig v out trace ∧ ExitPoint base (statePtr initial) (workPtr initial) x sk m out ∧
      Saved initial out ∧ RecordWrite (statePtr initial) (workPtr initial) true (byteView s.mem) (byteView out.mem) := by
  obtain ⟨out,trace,pub,exit⟩ := run.finish target slot loan
  have update := run.final_update target pub
  exact ⟨out,trace,pub,exit,h.saved.record_write off update,update⟩

end Discv5.RecordBuild.X86_64
