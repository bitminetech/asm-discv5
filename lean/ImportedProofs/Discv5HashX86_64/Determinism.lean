import ImportedProofs.Discv5HashX86_64.Public

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment)

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

theorem Prepared.unique {base : Val} {shaWord keccakWord : UInt32} {s left right : Cpu} {n : Nat}
    (a : Prepared base shaWord keccakWord s left n) (b : Prepared base shaWord keccakWord s right n) :
    left = right :=
  a.dispatch.run_eq.symm.trans b.dispatch.run_eq

theorem LocalSchedule.unique {base : Val} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {s left right : Cpu} {events : List Event}
    (a : LocalSchedule base env tick s events left) (b : LocalSchedule base env tick s events right) :
    left = right := by
  induction a generalizing right with
  | done => cases b; rfl
  | step _ actual _ _ _ _ ih =>
    cases b with
    | step _ actual' _ _ _ other =>
      have eq := actual.symm.trans actual'
      cases eq
      exact ih other

private theorem sha_unique {base : Val} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {s left right : Cpu} {events : List Event}
    (a : Crypto.X86_64.ScheduledExecution base env tick s events left)
    (b : Crypto.X86_64.ScheduledExecution base env tick s events right) :
    left = right := by
  induction a generalizing right with
  | nil => cases b; rfl
  | cons _ actual _ _ _ _ ih =>
    cases b with
    | cons _ actual' _ _ _ other =>
      have eq := Option.some.inj (actual.symm.trans actual')
      cases eq
      exact ih other

private theorem keccak_unique {base : Val} {authority : Authority} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {s left right : Cpu} {events : List Event}
    (a : Crypto.Keccak256.X86_64.ScheduledExecution base authority env tick s events left)
    (b : Crypto.Keccak256.X86_64.ScheduledExecution base authority env tick s events right) :
    left = right := by
  induction a generalizing right with
  | nil => cases b; rfl
  | step _ _ _ _ _ _ _ ih => cases b with | step _ _ _ _ _ _ other => exact ih other

theorem DigestExecution.unique {base sha keccak : Val} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {prepared left right : Cpu} {message : Crypto.Reference.ByteList} {start : Mem}
    {events : List Event}
    (a : DigestExecution base sha keccak prepared message env tick start left events)
    (b : DigestExecution base sha keccak prepared message env tick start right events) :
    left = right := by
  cases a with
  | sha chosen ran =>
    cases b with
    | sha _ other => exact sha_unique ran other
    | keccak differed _ => exact (differed chosen).elim
  | keccak chosen ran =>
    cases b with
    | sha differed _ => exact (chosen differed).elim
    | keccak _ other => exact keccak_unique ran other

end Discv5.Hash.X86_64
