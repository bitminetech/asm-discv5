import Proofs.Discv5DeriveKeysARM64Exit

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

def opening (s : State) := runDecoded entryCode s

def rejection (t : State) := runDecoded leave (statusRoute t)

structure Admitted (layout : LinkLayout) (s : State) : Prop where
  geometry : Layout s
  grants : Grants layout s
  host : ECDHImage layout s
  live : s.status = .Running

variable {layout : LinkLayout} {s t : State}

def AtReturn (layout : LinkLayout) (s t : State) (events : List Crypto.ARM64.Imported.InstructionObservation) :=
  let child := ecdhEntry layout s (opening s)
  Discv5.Imported.Secp256k1ECDH.ARM64.Call child t events (inputs s)

theorem Admitted.opened (h : Admitted layout s) : Entered s (opening s) :=
  h.grants.enter h.geometry

theorem Admitted.invoke (h : Admitted layout s) :
    ∃ t events, AtReturn layout s t events :=
  h.opened.call h.geometry h.grants h.host h.live

theorem Admitted.resume (h : Admitted layout s) {events}
    (run : AtReturn layout s t events) : Resumed s t :=
  h.opened.resume h.geometry run

theorem Admitted.reject (h : Admitted layout s) {events}
    (run : AtReturn layout s t events) (bad : ecdhStatus (inputs s) ≠ 0) :
    ReadyToLeave s (statusRoute t) ∧ Completed s (rejection t) := by
  have ready := (h.resume run).rejected bad
  exact ⟨ready, ready.finish h.geometry h.grants (h.opened.progress (t := t) run)⟩

end Discv5.DeriveKeys.ARM64
