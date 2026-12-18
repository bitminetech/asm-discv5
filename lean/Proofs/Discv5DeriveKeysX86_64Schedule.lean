import Proofs.Discv5DeriveKeysX86_64Machine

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

inductive Schedule (layout : LinkLayout) (s : Cpu) (a : Authority) {b : BorrowScope}
    (env : Environment b) : Nat → Cpu → List InstructionObservation → Cpu → Prop where
  | nil (tick t) : Schedule layout s a env tick t [] t
  | cons {tick t e i u es v}
      (head : Retire layout s a i {t with mem := env.memory tick t} e u)
      (tail : Schedule layout s a env (tick + 1) u es v) :
      Schedule layout s a env tick t (e :: es) v

variable {es fs : List InstructionObservation} {z : Cpu}

theorem Schedule.append (left : Schedule layout s a env tick t es u)
    (right : Schedule layout s a env (tick + es.length) u fs v) :
    Schedule layout s a env tick t (es ++ fs) v := by
  induction left with
  | nil => exact right
  | cons head _ ih =>
    refine .cons head (ih ?_)
    rwa [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc] at right

theorem Schedule.before (run : Schedule layout s a env tick t es u) (away : Detached layout s) :
    ∀ e ∈ es, InstructionObservation.pc e ≠ returnPC s := by
  induction run with
  | nil => simp
  | cons head _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | rest
    · obtain ⟨part, _, inside⟩ := head.location
      intro eq
      exact away part ((head.pc.symm.trans eq) ▸ inside)
    · exact ih e rest

theorem Schedule.unique (away : Detached layout s)
    (one : Schedule layout s a env tick t es u) (two : Schedule layout s a env tick t fs v)
    (l : u.rip = returnPC s) (r : v.rip = returnPC s) : es = fs ∧ u = v := by
  induction one generalizing fs v with
  | nil =>
    cases two with
    | nil => exact ⟨rfl, rfl⟩
    | cons head _ =>
      obtain ⟨part, _, inside⟩ := head.location
      exact (away part (by rw [← l]; exact inside)).elim
  | cons head _ ih =>
    cases two with
    | nil =>
      obtain ⟨part, _, inside⟩ := head.location
      exact (away part (by rw [← r]; exact inside)).elim
    | cons next later =>
      obtain ⟨rfl, rfl⟩ := head.unique next
      obtain ⟨rfl, rfl⟩ := ih later l r
      exact ⟨rfl, rfl⟩

structure Safe (layout : LinkLayout) (s : Cpu) (a : Authority) (b : BorrowScope)
    (t : Cpu) (es : List InstructionObservation) (u : Cpu) : Prop where
  accesses : ∀ e ∈ es, CallAccess b (InstructionObservation.access e)
  platform : platformState u = platformState t
  schedule : ∀ (env : Environment b) tick (m : Mem), KeepsBorrowed b t.mem.read m.read →
    ∃ out : Mem, Schedule layout s a env tick {t with mem := m} es {u with mem := out} ∧
      KeepsBorrowed b u.mem.read out.read

theorem Safe.append (l : Safe layout s a b t es u) (r : Safe layout s a b u fs v) :
    Safe layout s a b t (es ++ fs) v := by
  refine ⟨?_, r.platform.trans l.platform, ?_⟩
  · intro e hit
    exact (List.mem_append.mp hit).elim (l.accesses e) (r.accesses e)
  · intro env tick m agree
    obtain ⟨mid, first, same⟩ := l.schedule env tick m agree
    obtain ⟨out, second, rest⟩ := r.schedule env (tick + es.length) mid same
    exact ⟨out, first.append second, rest⟩

end Discv5.DeriveKeys.X86_64
