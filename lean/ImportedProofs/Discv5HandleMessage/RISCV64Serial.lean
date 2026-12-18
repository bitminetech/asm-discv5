import ImportedProofs.Discv5HandleMessage.RISCV64ParserStep

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Reseed.RISCV64
open Discv5.RLPDecode.RISCV64User (BatchLocalPath applyBatch)
open Rlp.Baseline (Event)

set_option maxRecDepth 38000
set_option maxHeartbeats 450000

/-- Replay only the Sail machine with the specified peer writes. The CPU
    correspondence and the access trace are established separately. -/
inductive NativeParser (layout : TranslatedMemory) (ram : Addr → Prop) :
    Machine → List (List (PeerWrite layout ram)) → List instruction → Machine → Prop
  | nil (s) : NativeParser layout ram s [] [] s
  | next {s t u batch batches ast tail}
      (retired : stepScalar.run (applyBatch s batch) = .ok (some ast) t)
      (rest : NativeParser layout ram t batches tail u) :
      NativeParser layout ram s (batch :: batches) (ast :: tail) u

variable {layout : TranslatedMemory} {ram : Addr → Prop} {s t u : Machine}
  {peers : List (List (PeerWrite layout ram))} {xs ys : List instruction}
  {before after : CPU} {ops : List Event}

theorem parser_native
    (path : BatchLocalPath layout ram s before peers xs ops t after) :
    NativeParser layout ram s peers xs t := by
  induction path with
  | nil => exact .nil _
  | cons _ _ retired _ _ ih => exact .next retired ih

theorem NativeParser.unique (left : NativeParser layout ram s peers xs t)
    (right : NativeParser layout ram s peers ys u) : t = u ∧ xs = ys := by
  induction left generalizing ys u with
  | nil => cases right; exact ⟨rfl,rfl⟩
  | next first _ ih =>
    cases right with
    | next other tail =>
      have same := first.symm.trans other
      cases same
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

end Discv5.HandleMessage.RISCV64
