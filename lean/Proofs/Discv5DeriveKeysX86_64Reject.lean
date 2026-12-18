import Proofs.Discv5DeriveKeysX86_64Exit

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Authority)
open Discv5.Imported.Secp256k1ECDH.X86_64 (scope)

def opening (s : Cpu) := execute entry s

def rejection (t : Cpu) := execute leave (statusRoute t)

structure Admitted (layout : LinkLayout) (s : Cpu) (a : Authority) : Prop where
  geometry : Layout s
  grants : Grants layout s a
  host : ECDHPlatform layout s a
  live : s.ms = none
  branch : canonical (s.rip + 434#64) = true
  target : canonical (returnPC s) = true

variable {layout : LinkLayout} {s t : Cpu} {a : Authority}

def AtReturn (layout : LinkLayout) (s t : Cpu) (a : Authority) (events : List Crypto.X86_64.Event) :=
  let child := ecdhEntry layout s (opening s)
  Discv5.Imported.Secp256k1ECDH.X86_64.Call child t (restrict (scope child) a) events (inputs s)

theorem Admitted.opened (h : Admitted layout s a) : Entered s (opening s) :=
  entry_effect s h.live

theorem Admitted.invoke (h : Admitted layout s a) :
    ∃ t events, AtReturn layout s t a events :=
  h.opened.call h.geometry h.grants h.host

theorem Admitted.resume (h : Admitted layout s a) {events}
    (run : AtReturn layout s t a events) : Resumed s t :=
  h.opened.resume h.geometry run

theorem Admitted.reject (h : Admitted layout s a) {events}
    (run : AtReturn layout s t a events) (bad : ecdhStatus (inputs s) ≠ 0) :
    ReadyToLeave s (statusRoute t) ∧ Completed s (rejection t) := by
  have ready := (h.resume run).rejected bad h.branch
  exact ⟨ready, ready.finish h.target⟩

end Discv5.DeriveKeys.X86_64
