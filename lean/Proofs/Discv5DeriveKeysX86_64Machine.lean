import Proofs.Discv5DeriveKeysX86_64Spans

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
open Crypto.Secp256k1.ECDH.X86_64 renaming family → familyAt
open Crypto.Secp256k1.ECDH.X86_64.Discv5Peer (key_fetch_unique)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Copy.X86_64 (Observation observe)

variable {b : BorrowScope} {env : Environment b} {tick : Nat}

abbrev InstructionObservation := Event ⊕ Observation

def InstructionObservation.access : InstructionObservation → AccessEvent
  | .inl (pc, i, data) => ReportedAccess pc i data
  | .inr e =>
    { reads := fun a => (∃ i < e.width, a = e.fetch + BitVec.ofNat 64 i) ∨
        ∃ p n, e.read = some (p, n) ∧ ∃ i < n, a = p + BitVec.ofNat 64 i
      writes := fun a => e.write = some a
      releases := fun _ => False
      changesProtection := fun _ => False }

def InstructionObservation.pc : InstructionObservation → Val
  | .inl e => e.1
  | .inr e => e.fetch

/-- One retirement on the linked image. Shared ECDH field operations may
have more than one decoding witness. They give the same instruction and
observation. The copy loop retires one REP iteration at a time. -/
inductive Retire (layout : LinkLayout) (s : Cpu) (a : Authority) :
    Site → Cpu → InstructionObservation → Cpu → Prop where
  | outer {t i data}
      (live : t.ms = none)
      (found : fetch decodeChunk (chunks layout) s.rip t = some i)
      (form : (family s.rip layout).form () i)
      (seen : (family s.rip layout).observes () t i = some data) :
      Retire layout s a .outer t (.inl (t.rip, i, data)) (step i t)
  | key {r t i data}
      (live : t.ms = none)
      (known : loaded ((familyAt (ecdhBase layout s)).bytes r) ((familyAt (ecdhBase layout s)).address r) t)
      (found : fetch ((familyAt (ecdhBase layout s)).decoder r) ((familyAt (ecdhBase layout s)).bytes r)
        ((familyAt (ecdhBase layout s)).address r) t = some i)
      (form : (familyAt (ecdhBase layout s)).form r i)
      (seen : (familyAt (ecdhBase layout s)).observes r t i = some data) :
      Retire layout s a .key t (.inl (t.rip, i, data)) (step i t)
  | hash {t e u}
      (op : ExpandTrace.Flat (hmacBase layout s) a t e u) :
      Retire layout s a .hash t (.inl e) u
  | copy {t i}
      (live : t.ms = none)
      (found : Discv5.Copy.X86_64.fetch (copyBase s) t = some i) :
      Retire layout s a .copy t (.inr (observe t i)) (step i t)

variable {i j : Site} {e f : InstructionObservation} {z : Cpu}

theorem Retire.location (r : Retire layout s a i t e u) : i.contains layout s t.rip := by
  cases r with
  | outer _ found => exact outer_span found
  | key _ known found => exact key_span known found
  | hash op => exact hash_span op
  | copy _ found => exact copy_span layout found

theorem Retire.pc (r : Retire layout s a i t e u) : InstructionObservation.pc e = t.rip := by
  cases r with
  | outer | key => rfl
  | hash op =>
    cases op with
    | body run => cases run; rfl
    | sha => rfl
  | @copy t i =>
    change (observe t i).fetch = _
    unfold observe
    split <;> first | rfl | split <;> rfl

theorem Retire.unique (l : Retire layout s a i t e u) (r : Retire layout s a j t f v) :
    e = f ∧ u = v := by
  cases Site.unique l.location r.location
  cases l with
  | outer _ left _ data =>
    cases r with
    | outer _ right _ more =>
      cases Option.some.inj (left.symm.trans right)
      cases Option.some.inj (data.symm.trans more)
      exact ⟨rfl, rfl⟩
  | key _ known left _ data =>
    cases r with
    | key _ other right _ more =>
      obtain ⟨rfl, obs⟩ := key_fetch_unique known other left right
      cases Option.some.inj (data.symm.trans (obs.trans more))
      exact ⟨rfl, rfl⟩
  | hash left =>
    cases r with
    | hash right =>
      obtain ⟨rfl, rfl⟩ := left.deterministic right
      exact ⟨rfl, rfl⟩
  | copy _ left =>
    cases r with
    | copy _ right =>
      cases Option.some.inj (left.symm.trans right)
      exact ⟨rfl, rfl⟩

end Discv5.DeriveKeys.X86_64
