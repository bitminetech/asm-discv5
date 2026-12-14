import ImportedProofs.Discv5ENRDecode.X86HashRun

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (BorrowScope KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

open Crypto.Baseline (CallAccess borrow_accesses_race_free)
open Crypto.X86_64 (Event ReportedAccess)
open Discv5.Hash.X86_64 (LocalPath LocalSchedule Prepared DigestExecution prefixEvents finalEvents
  allEvents AllowedEvent messageAt selector scope childState keccakEntry)
variable {s out : Cpu} {base sha keccak : Val} {a : Authority} {n : Nat} {sw kw : UInt32}
    {events : List Event} {outer : BorrowScope} {tick : Nat}

open Discv5.Hash.X86_64 (wrapper_effect audited_prefix audited_call checked_preparation
  checked_digest_stage checked_return_stage append_owned Runs)
open private Discv5.Hash.X86_64.audited_suffix from ImportedProofs.Discv5HashX86_64.Scheduled

theorem serial_segment (path : LocalPath base s events out)
    (owned : ∀ e ∈ events, AllowedEvent outer e) :
    LocalSchedule base (Discv5.Hash.X86_64.noPeer outer) tick s events out := by
  induction path generalizing tick with
  | done => exact .done _ _
  | @step s out i data events live df supported fetched observed _ ih =>
    obtain ⟨effect, writes, after, _⟩ := wrapper_effect (m := s.mem) supported live df observed
      (fun _ _ => rfl)
    refine .step fetched rfl observed ?_ (borrow_accesses_race_free _ _ _ (owned _ List.mem_cons_self)
      ((Discv5.Hash.X86_64.noPeer outer).permitted tick s)) (ih (fun e h => owned e (List.mem_cons_of_mem _ h)))
    intro p fixed
    change (step i s).mem.read p = s.mem.read p
    rw [after]
    exact effect.frame _ p (fun inside => fixed (writes p inside))

theorem HashRun.segments (run : HashRun base sha keccak sw kw a s out n events) :
    ∃ prepared middle, Prepared base sw kw s prepared n ∧
      LocalPath base s (Discv5.Hash.X86_64.prefixEvents base sha keccak s n) (childState base prepared sha keccak) ∧
      DigestExecution base sha keccak prepared (messageAt s n)
        (Discv5.Hash.X86_64.noPeer (scope s n base sha keccak))
        (Discv5.Hash.X86_64.prefixEvents base sha keccak s n).length (childState base prepared sha keccak).mem middle events ∧
      LocalPath base middle (finalEvents base s) out := by
  have entry := run.entry
  obtain ⟨prepared, ready⟩ := checked_preparation entry
  obtain ⟨setup, setupGrant⟩ := audited_prefix entry ready
  obtain ⟨call, callGrant⟩ := audited_call entry ready
  have path := setup.append call
  have grants : ∀ e ∈ Discv5.Hash.X86_64.prefixEvents base sha keccak s n, AllowedEvent (scope s n base sha keccak) e := by
    apply append_owned setupGrant
    intro e member
    obtain rfl := List.mem_singleton.mp member
    exact callGrant
  obtain ⟨inst, middle, seen, stage⟩ :=
    checked_digest_stage entry ready (Discv5.Hash.X86_64.noPeer (scope s n base sha keccak))
      (Discv5.Hash.X86_64.prefixEvents base sha keccak s n).length (childState base prepared sha keccak).mem
      (KeepsBorrowed.refl _ _)
  obtain ⟨last, returned, resume⟩ := checked_return_stage entry stage
  obtain ⟨tail, allowed, _, _⟩ := Discv5.Hash.X86_64.audited_suffix entry ready stage returned resume
  have serial : Runs base sha keccak sw kw s last n
      (Discv5.Hash.X86_64.noPeer (scope s n base sha keccak)) 0 seen :=
    ⟨prepared, _, middle, ready, stage.trace, serial_segment path grants,
      by simpa only [Nat.zero_add] using stage.execution, serial_segment tail allowed⟩
  obtain ⟨rfl, rfl⟩ := serial.unique run.execution
  exact ⟨prepared, middle, ready, path, stage.execution, tail⟩

end Discv5.ENRDecode.X86_64
