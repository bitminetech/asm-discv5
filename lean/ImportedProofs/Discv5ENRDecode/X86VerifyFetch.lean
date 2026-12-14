import Proofs.Discv5IDVerifyX86VerifierDecode
import ImportedProofs.Discv5ENRDecode.X86PointFetch

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope CallAccess)
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (fetch loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority authorized_event)

variable {R : Type} {f : Family R} {a : Authority} {t u : Cpu} {ops : List Event}

def UniqueFetch (f : Family R) : Prop :=
  ∀ {s : Cpu} {r q : R} {i j : Instr},
    (∀ image, loaded (f.bytes image) (f.address image) s) →
    fetch (f.decoder r) (f.bytes r) (f.address r) s = some i →
    fetch (f.decoder q) (f.bytes q) (f.address q) s = some j → i = j

theorem point_fetch (base : Val) : UniqueFetch (Discv5.Imported.Secp256k1Decompress.X86_64.family base) :=
  fun images left right => PointDecode.fetch_unique images left right

theorem verify_fetch (base : Val) : UniqueFetch (Discv5.Imported.Secp256k1Verify.X86_64.fullFamily base) :=
  fun images left right => Discv5.IDVerify.X86_64.verifier_fetch_unique images left right

theorem replay_access {scope : BorrowScope} (rights : ScopedAuthority scope a)
    (p : LinkedReplay f a t ops u) : ∀ e ∈ ops, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction p with
  | nil => simp
  | step _ _ _ _ allowed _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | later
    · exact authorized_event rights (fun p hit => (allowed.1 p hit).2)
        (fun a present p hit => (allowed.2 a present p hit).2)
    · exact ih e later

/-- Overlapping helper images can attach different access descriptions.
    At every executed address their fetched instruction must still agree. -/
theorem replay_endpoint {v : Cpu} {other : List Event} {stop : Val}
    (unique : UniqueFetch f) (code : ∀ r, CodeAuthority (f.bytes r) (f.address r) a)
    (images : ∀ r, loaded (f.bytes r) (f.address r) t)
    (left : LinkedReplay f a t ops u) (right : LinkedReplay f a t other v)
    (l : u.rip = stop) (r : v.rip = stop)
    (one : ∀ e ∈ ops, e.1 ≠ stop) (two : ∀ e ∈ other, e.1 ≠ stop) :
    ops.length = other.length ∧ u = v := by
  induction left generalizing v other with
  | nil =>
    cases right with
    | nil => exact ⟨rfl, rfl⟩
    | step => exact (two _ List.mem_cons_self l).elim
  | @step s out x i tail data live fetched form observed grants rest ih =>
    cases right with
    | nil => exact (one _ List.mem_cons_self r).elim
    | @step _ _ y j next otherData _ fetchOther _ _ _ restOther =>
      cases unique images fetched fetchOther
      have head := LinkedReplay.step (family := f) (r := x) live fetched form observed grants (.nil _)
      obtain ⟨length, last⟩ := ih (fun z => head.keeps_code (code z) (images z)) restOther l r
        (fun e hit => one e (List.mem_cons_of_mem _ hit))
        (fun e hit => two e (List.mem_cons_of_mem _ hit))
      exact ⟨congrArg (· + 1) length, last⟩

end Discv5.ENRDecode.X86_64
