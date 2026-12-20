import ImportedProofs.Secp256k1Sign.RecordResumptionRISCV64
import ImportedProofs.Secp256k1Sign.RecordReleaseRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPBytes.RISCV64 (link textRegion)

variable {s t u : CPU} {a b c d n : RegisterMachine} {layout : TranslatedMemory} {p : Placement}
    {xs : List RLPHeader.RISCV64.Access} {ys : List RLPBytes.RISCV64.Access}
    {plan env : Policy layout p} {tick now : Nat}

open Discv5.Reseed.RISCV64 (applyHistory_system applyHistory_frame)
variable {initial v : CPU} {entered start f : RegisterMachine} {events : List Copy.RISCV64.Access}

variable {signer : CPU}

theorem Resumption.produce (h : Resumption l (statePtr initial) x sk m initial signer s)
    (ok : s.reg 10 = 0)
    (ready : Ready layout p l initial entered s start)
    (os : LoopPlatform layout p l (statePtr initial) (workPtr initial) initial entered) (seen : ObservedWork layout (workPtr initial))
    (space : Space (statePtr initial) (workPtr initial))
    (code : ∀ q, (RLPHeader.RISCV64.textRegion (headPC l .record)).Contains q → layout.observed q)
    (visible : ∀ q, (textRegion (signaturePC l)).Contains q → layout.observed q)
    (header : ∀ n, Ready layout p l initial entered (listCall l .record s) n →
      HeaderWindow layout (storeLayout p) (headPC l .record) (statePtr initial) (workPtr initial) n)
    (raw : ∀ t c, CallerCode l t → t.pc = linkedAddress l + 0xc4 → t.reg 2 + 112 = workPtr initial →
      Ready layout p l initial entered (signatureCall l t) c →
      ∀ sig, SignaturePosition (workPtr initial) x sig c (signatureCall l t).mem →
      SignatureWindow layout p (signaturePC l) (statePtr initial) (workPtr initial) c)
    (loan : ∀ (u : CPU) n, u.pc = linkedAddress l + BitVec.ofNat 64 (bodyStart .record) →
      u.reg 2 + 112 = workPtr initial → Ready layout p l initial entered (bodyCall l .record u) n →
      CopyLoan layout p (bodyPC l .record) (scratchInput (workPtr initial)) (scratchOutput (workPtr initial)) n)
    (plan : Policy layout p) (tick : Nat) :
    ∃ sig v f xs ys events, Produced layout p l (statePtr initial) (workPtr initial) x sk m sig initial entered plan tick s start v f xs ys events := by
  obtain ⟨pc,signed⟩ := h.success ok
  exact RISCV64.produce signed ready os seen pc h.top h.ptr h.count space code visible header raw loan plan tick

theorem Resumption.finish (h : Resumption l (statePtr initial) x sk m initial signer s)
    (off : ∀ q, savedAt initial q → ¬Copy.ARM64.Within (statePtr initial + 184) 308 q)
    (run : Produced layout p l (statePtr initial) (workPtr initial) x sk m sig initial entered plan tick s start v f xs ys events)
    (os : LoopPlatform layout p l (statePtr initial) (workPtr initial) initial entered) (w : Writable l (statePtr initial) initial)
    (loan : ∀ a b, Ready layout p l initial entered a b →
      PublishArgs l v a (statePtr initial) (workPtr initial) (wire x sig) → (wire x sig).length ≤ 300 →
      CopyLoan layout p (linkedAddress l + relative l .publish) ⟨(workPtr initial),2112⟩ ⟨(statePtr initial),2096⟩ b) :
    ∃ out last trace, Publication layout p l (statePtr initial) (workPtr initial) x sig plan (payloadTick l tick xs ys + events.length)
        v (resumeAt plan (payloadTick l tick xs ys) events f) out last trace ∧
      Ready layout p l initial entered out last ∧ ExitPoint l (statePtr initial) (workPtr initial) x sk m out ∧
      Saved initial out ∧ RecordWrite (statePtr initial) (workPtr initial) false s.mem out.mem := by
  obtain ⟨out,last,trace,pub,ready,exit⟩ := run.finish os w loan
  have update := run.final_update pub
  exact ⟨out,last,trace,pub,ready,exit,h.saved.record_write (run.registers.trans pub.registers) off update,update⟩

end Discv5.RecordBuild.RISCV64
