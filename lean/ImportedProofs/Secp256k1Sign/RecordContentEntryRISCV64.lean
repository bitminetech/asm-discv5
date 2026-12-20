import ImportedProofs.Secp256k1Sign.RecordSignatureEntryRISCV64
import ImportedProofs.Secp256k1Sign.RecordCopyEntryRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

variable {sk : Vector UInt8 32} {signer : CPU} {before : Arm64.Memory}

theorem PayloadRun.enclose {history trace z now}
    (run : PayloadRun layout p l x sk initial entered m plan tick s z trace history)
    (fit : (payload x).length ≤ 233)
    (h : HelperPlatform layout p l (statePtr initial) (workPtr initial) initial entered) :
    ∃ n u t xs v w r ys, Enclosed layout p l (statePtr initial) (workPtr initial) x sk initial
      entered plan now s z n u t xs v w r ys := by
  obtain ⟨measured,_,ready,_⟩ := run.outcome
  exact measured.enclose ready h.os h.seen fit h.os.toSpace (h.images.head_seen .content)
    (fun _ a => h.header (measured.proceed fit) measured.stack a)
    (fun _ _ pc top a => h.body pc top a) plan now

theorem Resumption.tail (result : Resumption l (statePtr initial) x sk before initial signer s)
    (ready : Ready layout p l initial entered s m)
    (h : HelperPlatform layout p l (statePtr initial) (workPtr initial) initial entered)
    (off : ∀ q, savedAt initial q → ¬Copy.ARM64.Within (statePtr initial + 184) 308 q)
    (plan : Policy layout p) (tick : Nat) :
    ∃ out last observed, RecordTail layout p l (statePtr initial) (workPtr initial) x sk before
        initial entered plan tick s m out last observed ∧
      Ready layout p l initial entered out last ∧
      ExitPoint l (statePtr initial) (workPtr initial) x sk before out ∧
      Saved initial out ∧ RecordWrite (statePtr initial) (workPtr initial) false s.mem out.mem := by
  by_cases ok : s.reg 10 = 0
  · have pc := (result.success ok).1
    refine result.complete ready h.os h.seen h.os.toSpace (h.images.head_seen .record) ?_
      (fun _ a => h.header pc result.top a)
      (fun _ _ code ip top a _ pos => h.signature code ip top a pos)
      (fun _ _ ip top a => h.body ip top a) plan tick off h.writes ?_
    · rw [(helper_sites l .record).2.2.2];exact h.os.observedCode
    · intro sig v f xs ys events run a b current args _
      cases run with
      | run _ _ _ _ _ _ _ _ _ _ stack _ => exact h.publish current stack args
  · obtain ⟨exit,saved⟩ := result.failed ok
    exact ⟨s,m,none,.failed ok,ready,exit,saved,Update.refl _ _⟩

end Discv5.RecordBuild.RISCV64
