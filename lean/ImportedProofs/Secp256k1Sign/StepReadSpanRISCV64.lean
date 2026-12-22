import ImportedProofs.Secp256k1Sign.StepReadWalkRISCV64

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


variable {xs : List Checkpoint} {a : List ReadRows}

theorem ValidRead.rebase {d : List Access} {ptr origin : Word} {m : Nat}
    (h : ValidRead ptr n d)
    (short : n ≤ m) (endAt : ptr.toNat+n = origin.toNat+m) :
    ValidRead origin m d := by
  rcases h with empty | ⟨k,fit,eq⟩
  · exact .inl empty
  · have offset : origin + BitVec.ofNat 64 (m-n) = ptr := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have lt := ptr.isLt
      rw [Nat.mod_eq_of_lt (show m-n < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    refine .inr ⟨m-n+k,by omega,?_⟩
    rw [BitVec.ofNat_add,← BitVec.add_assoc,offset,eq]

theorem ReadWalk.inside (h : ReadWalk l base b s p n t xs a)
    (first : inScan base b s p n) :
    ∀ rows ∈ a, ∀ d ∈ rows, ValidRead (s.reg 22) n d := by
  induction h with
  | last done =>
    intro rows hit
    cases List.mem_singleton.mp hit
    exact (visit_reads first).inside _
  | @more s p n k t v rest tail step later ih =>
    intro rows hit
    rcases List.mem_cons.mp hit with rfl | after
    · exact (visit_reads first).inside _
    · obtain ⟨_,_,go,stop⟩ := step.advance_info first
      intro d mem
      have ok := ih go rows after d mem
      exact ok.rebase (Nat.sub_le _ _) (go.2.position.trans (by rw [stop,first.2.position]))

theorem cursorData_length (ops : List Operation) (s : CPU) :
    (cursorData ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i xs ih => rw [cursorData,List.length_cons,ih,List.length_cons]

theorem ReadWalk.lengths (h : ReadWalk l base b s p n t xs a) :
    a.map List.length = xs.map (fun c => c.instructions.length) := by
  induction h with
  | last done => simp only [List.map_cons,List.map_nil,cursorData_length,checkpoint]
  | more _ _ ih => simp only [List.map_cons,cursorData_length,checkpoint,ih]

end Discv5.Step.RISCV64
