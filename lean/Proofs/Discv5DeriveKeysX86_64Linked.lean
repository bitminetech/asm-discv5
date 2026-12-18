import Proofs.Discv5DeriveKeysX86_64Schedule

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (read8_of_cell)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {s t u v : Cpu} {layout : LinkLayout} {a : Authority}

open Crypto.X86_64 (Environment platformState ReportedAccess)
open Crypto.Baseline (BorrowScope AccessEvent CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority LinkedExecution)
open Crypto.X86_64.FieldReplay (fetch)
open Discv5.Imported.Secp256k1ECDH.X86_64 (familyAt key_fetch_unique)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Copy.X86_64 (Observation observe)

variable {b : BorrowScope} {env : Environment b} {tick : Nat}

open Crypto.X86_64.Linked (Family)
open Crypto.Keccak256 (byteLength)

def linkedTrace (es : List Event) : List InstructionObservation := es.map Sum.inl

private theorem linked_end {I : Type} {f : Family I} {auth : Authority}
    {op : Instr} {data : List Crypto.ARM64.Imported.DataAccess}
    (run : Crypto.X86_64.Linked.LinkedSchedule f auth env tick t [(t.rip, op, data)] u) :
    step op {t with mem := env.memory tick t} = u := by
  cases run with
  | step _ _ _ _ _ last => cases last; rfl

theorem linked_safe {I : Type} {f : Family I} {auth : Authority} {es : List Event}
    (run : LinkedReplay f auth t es u) (rights : ScopedAuthority b auth)
    (code : ∀ r, Crypto.X86_64.Linked.CodeAuthority (f.bytes r) (f.address r) auth)
    (known : ∀ r, loaded (f.bytes r) (f.address r) t)
    (tag : Site)
    (retire : ∀ r (x : Cpu) op data, x.ms = none →
      loaded (f.bytes r) (f.address r) x →
      fetch (f.decoder r) (f.bytes r) (f.address r) x = some op →
      f.form r op → f.observes r x op = some data →
      Retire layout s a tag x (.inl (x.rip, op, data)) (step op x)) :
    Safe layout s a b t (linkedTrace es) u := by
  refine ⟨?_, run.keeps_platform, ?_⟩
  · intro e hit
    obtain ⟨⟨pc, i, data⟩, member, rfl⟩ := List.mem_map.mp hit
    exact run.borrowed_accesses rights (pc, i, data) member
  · intro env tick m same
    have protectedCode : ∀ r, ∀ j < byteLength (f.bytes r), b.protected (f.address r + BitVec.ofNat 64 j) :=
      fun r j bound => rights.exec _ ((code r).code j bound).2
    induction run generalizing tick m with
    | nil => exact ⟨m, .nil _ _, same⟩
    | @step t u r op es data live found form seen grant rest ih =>
      have head : LinkedReplay f auth t [(t.rip, op, data)] (step op t) :=
        .step (r := r) live found form seen grant (.nil _)
      obtain ⟨mid, first, agreed⟩ := head.scheduled env rights protectedCode tick m same
      obtain ⟨out, tail, final⟩ := ih (fun q => head.keeps_code (code q) (known q)) (tick + 1) mid agreed
      let current := {t with mem := m}
      let incoming := env.memory tick current
      have before := same.trans (env.keeps tick current)
      have image : loaded (f.bytes r) (f.address r) {t with mem := incoming} := by
        intro j fit
        exact (congrArg UInt8.ofBitVec (before _ (protectedCode r j fit))).trans (known r j fit)
      have atSite := (Crypto.X86_64.FieldReplay.fetch_agrees (decoder := f.decoder r)
        before (protectedCode r)).trans found
      have observed : f.observes r {t with mem := incoming} op = some data := by
        rw [f.observes_overlay, seen]
      refine ⟨out, .cons (retire r _ _ _ live image atSite form observed) ?_, final⟩
      have eq : step op {t with mem := incoming} = {step op t with mem := mid} := linked_end first
      rw [eq]
      exact tail

theorem Wrapper.localSafe (w : Wrapper layout s a) (rights : ScopedAuthority b a)
    {es : List Event} (run : LinkedReplay (family s.rip layout) a t es u)
    (known : loaded (chunks layout) s.rip t) : Safe layout s a b t (linkedTrace es) u :=
  linked_safe run rights (fun _ => ⟨w.code.code, w.code.separate⟩) (fun _ => known)
    .outer (fun _ _ _ _ live _ found form seen => .outer live found form seen)

end Discv5.DeriveKeys.X86_64
