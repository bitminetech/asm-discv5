import ImportedProofs.Discv5SendMessage.Operands

namespace Discv5.SendMessage
open Crypto.Baseline (Address)

def Covers (perm : Address → Prop) (op : Option (Address × Nat)) : Prop :=
  ∀ a n, op = some (a,n) → ∀ k < n, perm (a + BitVec.ofNat 64 k)

structure Compatible (l : Layout) (code read write : Address → Prop) : Prop where
  shared : ∀ a, code a → ¬ write a
  exclusive : ∀ a, privateArea l a → ¬ read a ∧ ¬ write a

structure Rights (l : Layout) (code read write execute : Address → Prop) : Prop where
  data : ∀ a, privateArea l a → read a ∧ write a
  text : ∀ a, code a → execute a

variable {l : Layout} {code read write execute : Address → Prop} {op : Option (Address × Nat)}

theorem Operand.covers (h : Operand l op) :
    Covers (privateArea l) op := fun _ _ eq _ bound => h.owned eq _ bound

theorem Covers.map {p q : Address → Prop} (h : Covers p op)
    (f : ∀ a, p a → q a) : Covers q op :=
  fun a n eq k hk => f _ (h a n eq k hk)

theorem Rights.readable (g : Rights l code read write execute) (h : Operand l op) :
    Covers read op := h.covers.map fun a ha => (g.data a ha).1

theorem Rights.writable (g : Rights l code read write execute) (h : Operand l op) :
    Covers write op := h.covers.map fun a ha => (g.data a ha).2

theorem Compatible.avoids (g : Compatible l code read write) (h : Operand l op) :
    Covers (fun a => ¬ read a ∧ ¬ write a) op := h.covers.map g.exclusive

end Discv5.SendMessage
