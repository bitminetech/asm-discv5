import ImportedProofs.Secp256k1Sign.StepBudgetViewX86_64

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

variable {k : Nat} {xs : List Checkpoint} {tr : List ReadRows} {exec : Word → Prop}

def nextRows (stack cursor : Word) : ReadRows :=
  [some [⟨false,cursor,8⟩],some [⟨false,stack+8,8⟩,⟨true,stack+8,8⟩],some []]

def advanceRows (stack : Word) (xs : List Checkpoint) :=
  xs.dropLast.map (fun c => nextRows stack c.cursor)

theorem continued.data (h : continued l exec base b s p n k t) (first : inScan base b s p n) :
    16 ≤ n ∧ ∃ u, Round l base b s p n u ∧ u.rip = base+478 ∧
      Run l exec base u nextCode t ∧ cursorData nextCode u = nextRows s.regs.rsp (position s) := by
  cases h with
  | @advance u size kind round tag pc live back apart _ jump =>
    obtain ⟨least,room,_⟩ := more_result first (.advance round tag pc live back apart)
    refine ⟨least.trans room,u,round,pc,jump,?_⟩
    rw [next_data _ live,round.stack_after first,(round.result first).1.cursor]
    rfl

theorem Validation.nonempty (h : Validation l exec base b s p n t xs) : xs ≠ [] := by
  cases h <;> simp

theorem Validation.next_inside (h : Validation l exec base b s p n t xs) (first : inScan base b s p n) :
    ∀ c ∈ xs.dropLast, ∃ off : Nat, off+8 ≤ n ∧ c.cursor = position s + BitVec.ofNat 64 off := by
  induction h with
  | last => simp
  | @more s p n k t v rest step later ih =>
    obtain ⟨_,_,go,endEq⟩ := step.advance_info first
    have room := (step.data first).1
    have offset : position s + BitVec.ofNat 64 (n-(n-k)) = position t := by
      apply BitVec.eq_of_toNat_eq
      have a := first.2.position
      have d := go.2.position
      rw [endEq] at d
      have lt := (position t).isLt
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n-(n-k) < 2^64 by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    intro c hit
    rw [List.dropLast_cons_of_ne_nil later.nonempty] at hit
    rcases List.mem_cons.mp hit with rfl | mem
    · exact ⟨0,by omega,by simp [checkpoint]⟩
    obtain ⟨j,fit,eq⟩ := ih go _ mem
    exact ⟨n-(n-k)+j,by omega,by rw [BitVec.ofNat_add,← BitVec.add_assoc,offset,eq]⟩

end Discv5.Step.X86_64
