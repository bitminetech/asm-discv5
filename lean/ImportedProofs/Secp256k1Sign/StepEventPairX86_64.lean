import ImportedProofs.Secp256k1Sign.StepEventLogX86_64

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

variable {K L Q M R : Word → Prop} {x y : Cpu} {j : Input}

theorem Survey.end_address (h : Survey P l A base s t i)
    (a : Permit P L K l A base s i) (space : 65536 ≤ i.scratch) :
    (limit t).toNat = (start (testedScratch s)).toNat + i.count := by
  obtain ⟨_,log⟩ := h.inspect a
  unfold Inspection at log
  rw [if_neg (Nat.not_lt.mpr space)] at log
  obtain ⟨first,addr,_⟩ := log
  have f := h.checked space
  have saved : limit t = limit (scanning s) := by
    rw [limit,limit,f.stack]
    exact same_word _ _ _ (fun k hk => f.memory _ (.inr ⟨k,hk,rfl⟩))
  rw [saved,← addr]
  exact first.2.position.symm

theorem PublicCall.iterations_eq (pub : PublicCall s x i j)
    (a : Permit P L K l A base s i) (d : Permit Q M R l A base x j)
    (h : Survey P l A base s t i) (k : Survey Q l A base x y j) :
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
    have finish : limit t = limit y := by
      apply BitVec.eq_of_toNat_eq
      rw [h.end_address a space,k.end_address d right,pub.offset space,c.count]
    have stack := (pub.frames a d h k ok).2.2
    have work := (h.origins a ok).scratch.trans (pub.scratch.trans (k.origins d ready).scratch.symm)
    rw [finish,stack,work,c.node,c.events,c.count]

end Discv5.Step.X86_64
