import Proofs.Discv5IDVerifyX86CopyReplay
import Proofs.Discv5DeriveKeysX86_64KeySchedule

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

open Discv5.IDVerify.X86_64 (CopySchedule)
open private Discv5.IDVerify.X86_64.copy_replay_agreement from Proofs.Discv5IDVerifyX86CopyReplay
open Crypto.ARM64.Imported (caller_region_contains_offset)

def copyTrace (events : List Observation) : List InstructionObservation := events.map Sum.inr

private theorem copy_schedule {events : List Observation} {stop : Val}
    (run : CopySchedule env (copyBase s) stop tick t events u) :
    Schedule layout s a env tick t (copyTrace events) u := by
  induction run with
  | done => exact .nil _ _
  | next live _ fetched _ ih => exact .cons (.copy live fetched) ih

theorem CopyRun.safe {piece : Piece} {events : List Observation}
    (run : CopyRun piece s t u a events) (pc : t.rip = copyBase s)
    (w : Wrapper layout s a) (rights : ScopedAuthority b a) :
    Safe layout s a b t (copyTrace events) u := by
  have reads : ∀ e ∈ events, ∀ p n, e.read = some (p, n) → ∀ i < n,
      b.protected (p + BitVec.ofNat 64 i) :=
    fun e hit p n eq i bound => rights.read _ ((run.grants e hit).2.1 p n eq i bound).2
  have platform := congrArg platformState run.keptRegs
  refine ⟨?_, platform, ?_⟩
  · intro e he
    obtain ⟨obs, h, rfl⟩ := List.mem_map.mp he
    refine ⟨?_, fun p eq => rights.write p ((run.grants obs h).2.2 p eq).2, fun _ => id, fun _ => id⟩
    rintro p (⟨i, hi, rfl⟩ | ⟨q, n, read, i, hi, rfl⟩)
    · exact rights.exec _ ((run.grants obs h).1 i hi).2
    · exact reads obs h q n read i hi
  · intro env tick m same
    have code : ∀ i < Discv5.Copy.Image.x86_64.length, b.protected (t.rip + BitVec.ofNat 64 i) := by
      rw [pc]
      exact fun i hi => rights.exec _ (w.copy.executable _ (caller_region_contains_offset _ w.copy.valid i hi))
    obtain ⟨out, scheduled, kept⟩ :=
      Discv5.IDVerify.X86_64.copy_replay_agreement run.run.1 run.entry.dfClear code reads env tick m same
    nth_rw 1 [pc] at scheduled
    exact ⟨out, copy_schedule scheduled, kept⟩

theorem Transfer.safe {piece : Piece} {events : List Observation}
    (transfer : Transfer layout piece s t u a events)
    (w : Wrapper layout s a) (rights : ScopedAuthority b a) (active : Active s t)
    (pc : t.rip = s.rip + BitVec.ofNat 64 (copySetup piece).offset) :
    Safe layout s a b t (linkedTrace (dispatchTrace layout (copySetup piece) t) ++ copyTrace events) u :=
  (w.staged rights active (copySetup piece) pc).append
    (transfer.native.safe (transfer.moved.ready.site w.geometry layout).pc w rights)

end Discv5.DeriveKeys.X86_64
