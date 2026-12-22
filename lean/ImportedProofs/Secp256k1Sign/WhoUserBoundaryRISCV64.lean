import ImportedProofs.Secp256k1Sign.WhoUserRequestRISCV64

namespace Discv5.RISCV64.UserRAM

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open Discv5.RequestFind.RISCV64

theorem boundary {s : RegisterMachine} {base : Addr}
    (b : Board s) (r : Resident s) (exec : ∀ a, InputCode base a → executable a)
    (input : ∀ a, InputData placement s a → ordinary a)
    (stackWrite : ∀ a, (stack s).Contains a → writable a)
    (contextSpan : LinuxRAM.Span (contextLoan s) (context s) 8)
    (aligned : (context s).toNat % 8 = 0)
    (apart : ∀ a, (stack s).Contains a → ¬InputCode base a ∧ ¬InputData placement s a) :
    Boundary placement s base := by
  have onStack (a : Addr) (h : (stack s).Contains a) : ordinary a :=
    Nat.lt_trans (stackWrite a h) (by decide : 1048576 < total)
  refine ⟨b.user,?_,?_,?_,?_,?_,?_,?_,?_,exec,?_,stackWrite,onStack,fun _ _ _ _ _ => rfl,
    ?_,fun _ _ _ _ eq => eq⟩
  · intro t st
    have board := requestBoard b st
    exact ⟨run_currentlyEnabled_zca t board.misa,(decode board).landing⟩
  · intro t st a n widths grant align
    apply requestRead (requestBoard b st) (r.retain st.2) (by omega) (by omega)
      align (.inr (.inr rfl))
    intro i hi
    exact (exec _ (grant.imp (fun h => h i hi) (fun h => h i hi))).2
  · intro t st a h
    apply requestRead (requestBoard b st) (r.retain st.2) (by decide) (by decide)
      (Nat.mod_one a.toNat) (.inl rfl)
    intro i hi
    have eq : i = 0 := by omega
    subst i
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact input a (.inr h)
  · intro t st
    exact requestRead (requestBoard b st) (r.retain st.2) (by decide) (by decide) aligned
      (.inl rfl) (fun i hi => input _ (.inl (contextSpan i hi)))
  · intro t st a h align
    exact requestRead (requestBoard b st) (r.retain st.2) (by decide) (by decide) align
      (.inl rfl) (fun i hi => onStack _ (h i hi))
  · intro t st a h align
    have first := h 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at first
    exact requestWrite (requestBoard b st) (stackWrite _ first) align
  · intro t st a _
    exact unmasked (requestBoard b st) a _ (.inl rfl)
  · intro t st
    have board := requestBoard b st
    exact ⟨_,_,board.status,rfl,mode board⟩
  · intro a grant
    exact grant.elim (input a) (onStack a)
  · intro x y use stackHit eq
    change x = y at eq
    subst x
    exact use.elim (apart y stackHit).1 (apart y stackHit).2

end Discv5.RISCV64.UserRAM
