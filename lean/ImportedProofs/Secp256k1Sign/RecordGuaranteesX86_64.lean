import ImportedProofs.Secp256k1Sign.RecordPlatformX86_64

import ImportedProofs.Secp256k1Sign.RecordOutcome

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire

variable {l : LinkLayout} {link : HashLink} {scope scope' : BorrowScope} {a b : Authority}
  {i j s t u v : Cpu} {x : Input} {sk sk' : Vector UInt8 32}
  {e : FrontEvents} {c : Nested false .linux (childPC l i.rip .sign)}
  {env : Environment scope} {tick : Nat}

theorem Observed.guarantees {out seqBytes fields more obs}
    (entry : Resources l link scope a i x sk)
    (h : Observed l link a i x sk env tick out seqBytes fields more obs) :
    PublicationResult (byteView i.mem) (byteView (execute leave out).mem) (statePtr i) (execute leave out).regs.rax x sk ∧
    (IDVerify.X86_64.CallerABI.Returned i out (execute leave out) ∧
      Crypto.X86_64.SHA.stablePlatform (execute leave out) = Crypto.X86_64.SHA.stablePlatform i) ∧
    (∀ q, scope.protected q → ¬footprint (statePtr i) (workPtr i) q →
      (byteView (execute leave out).mem).cells q = (byteView i.mem).cells q) ∧
    ticks seqBytes fields more ≤ budget l i x := by
  have run := h.execution
  exact ⟨run.exit_path.result.published entry.data.valid,⟨run.exit_path.abi,run.platform⟩,
    run.frame entry.room,run.bound⟩

theorem Resources.witness (entry : Resources l link scope a i x sk)
    (env : Environment scope) (tick : Nat) :
    ∃ out seqBytes fields more obs, Observed l link a i x sk env tick out seqBytes fields more obs := by
  obtain ⟨out,_,seqBytes,fields,more,_,obs,run,_,_,_⟩ :=
    entry.observed entry env env tick tick ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨out,seqBytes,fields,more,obs,run⟩

end Discv5.RecordBuild.X86_64
