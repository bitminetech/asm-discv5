import ImportedProofs.Discv5ENRDecode.X86SeparatedPC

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

open Crypto.X86_64 (Event Environment)
open Crypto.Baseline (BorrowScope)
open Crypto.X86_64.Linked (Family)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)

variable {base sha keccak stop : Val} {layout : LinkLayout} {t u : Cpu} {a : Authority}
    {outer : BorrowScope} {tick : Nat} {env : Environment outer} {ops : List Event}

theorem hash_local_avoids (outside : (stop - base).toNat ∉ Discv5.Hash.X86_64.offsets)
    (ran : Discv5.Hash.X86_64.LocalSchedule base env tick t ops u) : AvoidsPC stop ops := by
  induction ran with
  | done => intro _ hit; contradiction
  | @step tick s next out i data tail fetched executed observed frame race rest ih =>
    intro op hit
    rcases List.mem_cons.mp hit with rfl | after
    · change s.rip ≠ stop
      intro eq
      unfold Discv5.Hash.X86_64.fetch at fetched
      change (if (s.rip - base).toNat ∈ Discv5.Hash.X86_64.offsets then _ else none) = some i at fetched
      rw [if_neg (eq.symm ▸ outside : (s.rip - base).toNat ∉ Discv5.Hash.X86_64.offsets)] at fetched
      contradiction
    · exact ih op after

theorem sha_avoids (outside : Crypto.X86_64.codeEnd ≤ (stop - base).toNat)
    (ran : Crypto.X86_64.ScheduledExecution base env tick t ops u) : AvoidsPC stop ops := by
  induction ran with
  | nil => intro _ hit; contradiction
  | @cons tick s next out i data tail fetched executed observed frame race rest ih =>
    intro op hit
    rcases List.mem_cons.mp hit with rfl | after
    · change s.rip ≠ stop
      intro eq
      unfold Crypto.X86_64.fetch at fetched
      obtain ⟨_, granted, _⟩ := Option.bind_eq_some_iff.mp fetched
      have inside : (s.rip - base).toNat < Crypto.X86_64.codeEnd := by
        by_contra invalid
        simp [guard] at granted
        exact invalid granted
      rw [eq] at inside
      exact Nat.not_lt.mpr outside inside
    · exact ih op after

theorem keccak_avoids (outside : Crypto.Keccak256.X86_64.decodeAt (stop - base).toNat = none)
    (ran : Crypto.Keccak256.X86_64.ScheduledExecution base a env tick t ops u) : AvoidsPC stop ops := by
  induction ran with
  | nil => intro _ hit; contradiction
  | @step tick s out i tail data live modeled fetched observed grants race rest ih =>
    intro op hit
    rcases List.mem_cons.mp hit with rfl | after
    · change s.rip ≠ stop
      intro eq
      change (Crypto.Keccak256.X86_64.decodeAt (s.rip - base).toNat).bind _ = some i at fetched
      rw [eq, outside] at fetched
      contradiction
    · exact ih op after

theorem ExternalPC.hash_avoids {sw kw : UInt32} {n : Nat}
    (apart : ExternalPC base layout a sha keccak stop)
    (run : HashRun (hashBase base) sha keccak sw kw a t u n ops) :
    AvoidsPC stop (Discv5.Hash.X86_64.allEvents (hashBase base) sha keccak t n ops) := by
  obtain ⟨_, _, _, _, _, first, child, last⟩ := run.execution.witness
  refine ((hash_local_avoids apart.hash first).append ?_).append (hash_local_avoids apart.hash last)
  cases child with
  | sha _ path => exact sha_avoids apart.shaCode path
  | keccak _ path => exact keccak_avoids apart.keccakCode path

end Discv5.ENRDecode.X86_64
