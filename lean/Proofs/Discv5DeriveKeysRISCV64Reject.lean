import Proofs.Discv5DeriveKeysRISCV64Exit

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)

def opening (s : CPU) := entryState s

def rejection (t : CPU) := exitState (statusRoute t)

structure Admitted (layout : LinkLayout) (s : CPU) : Prop where
  geometry : Layout s
  grants : Grants layout s
  host : ECDHPlatform layout s
  link : s.reg 1 &&& ~~~(1#64) = s.reg 1

variable {layout : LinkLayout} {s t : CPU}

def AtReturn (layout : LinkLayout) (s t : CPU) (events : List (List Crypto.RISCV64.Access)) :=
  let child := ecdhEntry layout s (opening s)
  Discv5.Imported.Secp256k1ECDH.RISCV64.Call child t events (inputs s)

theorem Admitted.opened (_h : Admitted layout s) : Entered s (opening s) :=
  entry_effect s

theorem Admitted.invoke (h : Admitted layout s) :
    ∃ t events, AtReturn layout s t events :=
  h.opened.call h.geometry h.grants h.host

theorem Admitted.resume (h : Admitted layout s) {events}
    (run : AtReturn layout s t events) : Resumed s t :=
  h.opened.resume h.geometry run

theorem Admitted.reject (h : Admitted layout s) {events}
    (run : AtReturn layout s t events) (bad : ecdhStatus (inputs s) ≠ 0) :
    ReadyToLeave s (statusRoute t) ∧ Completed s (rejection t) := by
  have ready := (h.resume run).rejected bad
    (resumed_platform run 3 (.inl rfl)) (resumed_platform run 4 (.inr rfl))
  exact ⟨ready, ready.finish h.link⟩

end Discv5.DeriveKeys.RISCV64
