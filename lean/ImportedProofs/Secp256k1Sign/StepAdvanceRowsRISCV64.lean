import ImportedProofs.Secp256k1Sign.StepBudgetViewRISCV64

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


variable {k : Nat} {xs : List Checkpoint} {tr : List ReadRows}

def nextRows (cursor : Word) : ReadRows :=
  [[Access.read (cursor+0) .double],[],[],[]]

def advanceRows (xs : List Checkpoint) :=
  xs.dropLast.map (fun c => nextRows c.cursor)

theorem continued.data (h : continued l base b s p n k t) (first : inScan base b s p n) :
    16 ≤ n ∧ ∃ u, Round l base b s p n u ∧ u.pc = base+348 ∧
      Run l base u (nextCode.map ordinary) t ∧ cursorData (nextCode.map ordinary) u = nextRows (s.reg 22) := by
  cases h with
  | @advance u size kind round tag pc  _ jump =>
    obtain ⟨least,room,_⟩ := more_result first (.advance round tag pc )
    refine ⟨least.trans room,u,round,pc,jump,?_⟩
    rw [next_data,(round.result first).1.cursor]
    rfl

theorem Validation.nonempty (h : Validation l base b s p n t xs) : xs ≠ [] := by
  cases h <;> simp

theorem Validation.next_inside (h : Validation l base b s p n t xs) (first : inScan base b s p n) :
    ∀ c ∈ xs.dropLast, ∃ off : Nat, off+8 ≤ n ∧ c.cursor = s.reg 22 + BitVec.ofNat 64 off := by
  induction h with
  | last => simp
  | @more s p n k t v rest step later ih =>
    obtain ⟨_,_,go,endEq⟩ := step.advance_info first
    have room := (step.data first).1
    have offset : s.reg 22 + BitVec.ofNat 64 (n-(n-k)) = t.reg 22 := by
      apply BitVec.eq_of_toNat_eq
      have a := first.2.position
      have d := go.2.position
      rw [endEq] at d
      have lt := (t.reg 22).isLt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n-(n-k) < 2^64 by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    intro c hit
    rw [List.dropLast_cons_of_ne_nil later.nonempty] at hit
    rcases List.mem_cons.mp hit with rfl | mem
    · exact ⟨0,by omega,by simp [checkpoint]⟩
    obtain ⟨j,fit,eq⟩ := ih go _ mem
    exact ⟨n-(n-k)+j,by omega,by rw [BitVec.ofNat_add,← BitVec.add_assoc,offset,eq]⟩

end Discv5.Step.RISCV64
