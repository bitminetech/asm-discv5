import ImportedProofs.Secp256k1Sign.StepAdvanceRowsRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


variable {xs : List Checkpoint} {ys : List ReadRows}

inductive Advances (l : LinkLayout) (base : Word) (b : Stream) :
    CPU → Nat → Nat → CPU → List Checkpoint → List ReadRows → Prop where
  | last {s p n t} (done : stopped l base b s p n t) :
      Advances l base b s p n t [checkpoint s b p n t.pc] []
  | more {s p n k t v rest tail u} (step : continued l base b s p n k t)
      (round : Round l base b s p n u) (pc : u.pc = base+348)
      (run : Run l base u (nextCode.map ordinary) t)
      (later : Advances l base b t (p+k) (n-k) v rest tail) :
      Advances l base b s p n v (checkpoint s b p n (base+348) :: rest)
        (cursorData (nextCode.map ordinary) u :: tail)

theorem Validation.advances (h : Validation l base b s p n t xs)
    (first : inScan base b s p n) :
    Advances l base b s p n t xs (advanceRows xs) := by
  induction h with
  | last done => exact .last done
  | more step rest ih =>
    obtain ⟨_,u,round,pc,run,data⟩ := step.data first
    have tail := ih (step.advance_info first).2.2.1
    have combined := Advances.more step round pc run tail
    rw [data] at combined
    rw [advanceRows,List.dropLast_cons_of_ne_nil rest.nonempty,List.map_cons]
    exact combined

theorem key_data (result : Word) (s : CPU) :
    cursorData (keyPath result) s = List.replicate (keyPath result).length ([]) := by
  unfold keyPath
  split <;> rfl

end Discv5.Step.RISCV64
