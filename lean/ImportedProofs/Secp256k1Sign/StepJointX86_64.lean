import ImportedProofs.Secp256k1Sign.StepSharedWorkX86_64
import ImportedProofs.Secp256k1Sign.StepShortTraceX86_64
import ImportedProofs.Secp256k1Sign.StepVisitCostX86_64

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

variable {K L Q M R : Word → Prop} {j : Input} {a d w v y z : Cpu}

theorem Committed.close (c : Committed L K l A base t a y z i es) (one : Permit P L K l A base s i)
    (h : Survey P l A base s t i) (ok : i.check = .ready es) :
    Completed P L K l A base s t (success z) (restored (success z)) i := by
  have before := c.returning h one.retained
  have exit := before.close one.entry one.privateStack (one.release t es a y z h ok c)
  refine ⟨h,.commit ok c,?_⟩
  rw [ok]
  exact exit

theorem Survey.cancel (h : Survey P l A base s t i) (one : Permit P L K l A base s i)
    (failed : i.check.status ≠ 0) : Completed P L K l A base s t t (restored t) i := by
  have stack : HeldStack P s := fun k hk => one.retained _ (one.privateStack k hk)
  have before := h.rejected failed
  exact ⟨h,.reject failed,before.close one.entry stack (one.reject t h failed)⟩

inductive ChildPair (L K M R : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (i j : Input) (t v : Cpu) : Cpu → Cpu → Prop where
  | reject (left : i.check.status ≠ 0) (right : j.check.status ≠ 0) :
      ChildPair L K M R l A base i j t v t v
  | send {es f g} (left : i.check = .ready es) (right : j.check = .ready es)
      (pair : Together L K M R l A base t v i j es f g) :
      ChildPair L K M R l A base i j t v (success f) (success g)

theorem Shared.complete (pub : Shared P L K Q M R l A base s w i j)
    (one : Permit P L K l A base s i) (two : Permit Q M R l A base w j) :
    ∃ t v x y, Completed P L K l A base s t x (restored x) i ∧
      Completed Q M R l A base w v y (restored y) j ∧ ChildPair L K M R l A base i j t v x y := by
  obtain ⟨t,h⟩ := one.entry.survey one.survey
  obtain ⟨v,k⟩ := two.entry.survey two.survey
  have eq := pub.request.call.request.check
  by_cases failed : i.check.status ≠ 0
  · have other : j.check.status ≠ 0 := by rw [← eq]; exact failed
    exact ⟨_,_,_,_,h.cancel one failed,k.cancel two other,.reject failed other⟩
  have ready : ∃ es, i.check = .ready es := by
    cases e : i.check with
    | ready es => exact ⟨es,rfl⟩
    | _ => simp [e,Verdict.status] at failed
  obtain ⟨es,ok⟩ := ready
  obtain ⟨f,g,pair⟩ := pub.commits one two h k ok
  have ready' := eq.symm.trans ok
  have witness := pair
  obtain ⟨_,_,_,_,left,right,_,_⟩ := witness
  exact ⟨_,_,_,_,left.close one h ok,right.close two k ready',.send ok ready' pair⟩

namespace Example

theorem shared : Shared held held held held held held .linuxNode auth 2097152
    (cpu false) (cpu true) (input false) (input true) := by
  refine ⟨comparable,?_⟩
  intro t v es a d _ _ ok
  rw [short] at ok
  contradiction

end Example

end Discv5.Step.X86_64
