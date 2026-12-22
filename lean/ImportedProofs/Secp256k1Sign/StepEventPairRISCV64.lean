import ImportedProofs.Secp256k1Sign.StepEventLogRISCV64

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

variable {K L Q M R : Word → Prop} {x y : CPU} {j : Input}

theorem Survey.end_address (h : Survey P l base s t i)
    (a : Permit P L K l base s i) (space : 65536 ≤ i.scratch) :
    (t.reg 23).toNat = (start (testedScratch s)).toNat + i.count := by
  obtain ⟨_,log⟩ := h.inspect a
  unfold Inspection at log
  rw [if_neg (Nat.not_lt.mpr space)] at log
  obtain ⟨first,addr,_⟩ := log
  have f := h.checked space
  have saved : t.reg 23 = (scanning s).reg 23 := f.stop
  rw [saved,← addr]
  exact first.2.position.symm

theorem PublicCall.iterations_eq (pub : PublicCall s x i j)
    (a : Permit P L K l base s i) (d : Permit Q M R l base x j)
    (h : Survey P l base s t i) (k : Survey Q l base x y j) :
    iterations base t i = iterations base y j := by
  have c := pub.request
  unfold iterations
  rw [← c.check]
  cases ok : i.check with
  | short | invalid => rfl
  | ready es =>
    have ready := c.check.symm.trans ok
    have space := ((ready_iff _ _).mp ok).1
    have right := ((ready_iff _ _).mp ready).1
    have finish : t.reg 23 = y.reg 23 := by
      apply BitVec.eq_of_toNat_eq
      rw [h.end_address a space,k.end_address d right,pub.offset space,c.count]
    have stack := (pub.frames a d h k ok).2.2
    have work := (h.origins a ok).scratch.trans (pub.scratch.trans (k.origins d ready).scratch.symm)
    rw [finish,stack,work,c.node,c.events,c.count]

end Discv5.Step.RISCV64
