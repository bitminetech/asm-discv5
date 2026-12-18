import Proofs.Discv5DeriveKeysX86_64MoveSchedule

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

open Crypto.HMACSHA256.X86_64 (shaAddress ProgramStep LinkedSchedule)
open Crypto.X86_64 (ScheduledExecution)

structure Subgrant (child parent : Authority) : Prop where
  read : ∀ p, child.readable p → parent.readable p
  write : ∀ p, child.writable p → parent.writable p
  exec : ∀ p, child.executable p → parent.executable p

variable {child : Authority} {events : List Event}

theorem Subgrant.scoped (sub : Subgrant child a) (rights : ScopedAuthority b a) :
    ScopedAuthority b child :=
  ⟨fun p h => rights.read p (sub.read p h), fun p h => rights.write p (sub.write p h),
    fun p h => rights.exec p (sub.exec p h)⟩

theorem Subgrant.hash {base : Val} {e : Event} (sub : Subgrant child a)
    (op : ProgramStep base child t e u) : ProgramStep base a t e u := by
  cases op with
  | localStep kind found form live df data grant =>
    refine .localStep kind found form live df data ⟨fun p hit =>
      ⟨(grant.1 p hit).1, sub.exec p (grant.1 p hit).2⟩, ?_⟩
    intro access mem p hit
    obtain ⟨ok, right⟩ := grant.2 access mem p hit
    refine ⟨ok, ?_⟩
    split at right <;> rename_i cond
    · rw [if_pos cond]; exact sub.write p right
    · rw [if_neg cond]; exact sub.read p right

theorem scheduled_sha (run : ScheduledExecution (shaAddress (hmacBase layout s)) env tick t events u) :
    Schedule layout s a env tick t (linkedTrace events) u := by
  induction run with
  | nil => exact .nil _ _
  | cons found step data _ _ _ ih => exact .cons (.hash (.sha found step data)) ih

theorem scheduled_hash (sub : Subgrant child a)
    (run : LinkedSchedule (hmacBase layout s) child env tick t events u) :
    Schedule layout s a env tick t (linkedTrace events) u := by
  induction run with
  | nil => exact .nil _ _
  | localStep op _ _ ih => exact .cons (.hash (.body (sub.hash op))) ih
  | hash call _ ih =>
    rw [linkedTrace, List.map_append]
    apply (scheduled_sha call).append
    simpa only [linkedTrace, List.length_map] using ih

theorem hash_safe (sub : Subgrant child a) (rights : ScopedAuthority b a)
    (run : LinkedExecution (hmacBase layout s) child t events u) :
    Safe layout s a b t (linkedTrace events) u := by
  have borrowed := run.borrowed_accesses (sub.scoped rights)
  refine ⟨?_, run.platform, ?_⟩
  · intro e h
    obtain ⟨⟨pc, i, data⟩, member, rfl⟩ := List.mem_map.mp h
    exact borrowed (pc, i, data) member
  · intro env tick m same
    obtain ⟨out, schedule, after⟩ := run.schedule env borrowed tick m same
    exact ⟨out, scheduled_hash sub schedule, after⟩

theorem extract_subgrant (base : Val) (t : Cpu) (a : Authority) :
    Subgrant (hashRights base t a) a :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

theorem expand_subgrant (base : Val) (t : Cpu) (a : Authority) :
    Subgrant (expandRights base t a) a :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

end Discv5.DeriveKeys.X86_64
