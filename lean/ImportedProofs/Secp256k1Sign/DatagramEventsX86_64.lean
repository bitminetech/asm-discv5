import ImportedProofs.Secp256k1Sign.DatagramFragmentX86_64
import ImportedProofs.Secp256k1Sign.DatagramTraceX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeFrameTraceX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Baseline (Authority)

set_option maxRecDepth 52000
set_option maxHeartbeats 6500000

variable {l : LinkLayout} {b : Block} {A : Authority} {s t : Cpu}

theorem operands_match (localBlock : b.edge = none) (u : Cpu) :
    ∀ i ∈ block l b, Image.parent.observes u i = localAccesses u i := by
  cases b <;> simp only [Block.edge,reduceCtorEq] at localBlock
  all_goals
    simp only [block,List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq]
    repeat' constructor

theorem Replay.events {xs tr} (run : Replay A s xs tr t) (localBlock : b.edge = none)
    (inside : ∀ i ∈ xs, i ∈ block l b) : tr = parentTrace xs s := by
  induction run with
  | nil => rfl
  | @next s t i xs tr data _ _ _ seen _ _ ih =>
    rw [parentTrace,operands_match localBlock s i (inside _ (by simp)),seen,
      ih (fun _ h => inside _ (List.mem_cons_of_mem _ h))]
    rfl

theorem block_replay (localBlock : b.edge = none)
    (run : Replay A s (block l b) tr t) : tr = parentTrace (block l b) s :=
  run.events localBlock (fun _ h => h)

end Discv5.OnDatagram.X86_64
