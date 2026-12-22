import ImportedProofs.Secp256k1Sign.StepAdvanceRowsX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

variable {xs : List Checkpoint} {ys : List ReadRows} {exec : Word → Prop}

inductive Advances (l : LinkLayout) (exec : Word → Prop) (base : Word) (b : Stream) :
    Cpu → Nat → Nat → Cpu → List Checkpoint → List ReadRows → Prop where
  | last {s p n t} (done : stopped l exec base b s p n t) :
      Advances l exec base b s p n t [checkpoint s b p n t.rip] []
  | more {s p n k t v rest tail u} (step : continued l exec base b s p n k t)
      (round : Round l base b s p n u) (pc : u.rip = base+478)
      (run : Run l exec base u nextCode t)
      (later : Advances l exec base b t (p+k) (n-k) v rest tail) :
      Advances l exec base b s p n v (checkpoint s b p n (base+478) :: rest)
        (cursorData nextCode u :: tail)

theorem Validation.advances (h : Validation l exec base b s p n t xs)
    (first : inScan base b s p n) :
    Advances l exec base b s p n t xs (advanceRows s.regs.rsp xs) := by
  induction h with
  | last done => exact .last done
  | more step rest ih =>
    obtain ⟨_,u,round,pc,run,data⟩ := step.data first
    have tail := ih (step.advance_info first).2.2.1
    have combined := Advances.more step round pc run tail
    rw [data,step.stack first] at combined
    rw [advanceRows,List.dropLast_cons_of_ne_nil rest.nonempty,List.map_cons]
    exact combined

theorem key_data (result : Word) (s : Cpu) :
    cursorData (keyPath result) s = List.replicate (keyPath result).length (some []) := by
  unfold keyPath
  split <;> rfl

theorem call_data (l : LinkLayout) (e : Edge) (s : Cpu) :
    cursorData [branch l e] s = [some [⟨true,s.regs.rsp-8,8⟩]] := rfl

end Discv5.Step.X86_64
