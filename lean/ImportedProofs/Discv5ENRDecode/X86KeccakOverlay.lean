import ImportedProofs.Discv5ENRDecode.X86HashSerial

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

open Crypto.Keccak256.X86_64 (ScheduledExecution modeled_memory_effect modeled_platform
  decodeAt decoded_supported)
open Crypto.X86_64 (ReadsAgree)
open Crypto.HMACSHA256.X86_64 (localAccesses_overlay)

private theorem intact_fetch {m : Mem} {i : Instr}
    (code : ∀ j < 1984, m.read (base + BitVec.ofNat 64 j) = s.mem.read (base + BitVec.ofNat 64 j))
    (fetch : Crypto.Keccak256.X86_64.fetch base s = some i) :
    Crypto.Keccak256.X86_64.fetch base {s with mem := m} = some i := by
  let start := (s.rip - base).toNat
  change (Crypto.Keccak256.X86_64.decodeAt start).bind _ = some i at fetch
  obtain ⟨op, hit, bytes⟩ := Option.bind_eq_some_iff.mp fetch
  have fits := (decoded_supported hit).2
  have size : Crypto.Keccak256.byteLength Crypto.Keccak256.X86_64.instructions ≤ 1984 := by decide +kernel
  have address : s.rip = base + BitVec.ofNat 64 start := by unfold start; bv_omega
  change (Crypto.Keccak256.X86_64.decodeAt start).bind (fun op => Crypto.Keccak256.X86_64.decodeChunk
    (Crypto.Keccak256.fetchBytes (fun p => UInt8.ofBitVec (m.read p)) s.rip op.len)) = some i
  rw [hit, Option.bind_some, ← bytes]
  apply congrArg Crypto.Keccak256.X86_64.decodeChunk
  unfold Crypto.Keccak256.fetchBytes
  apply congrArg List.toArray
  apply List.map_congr_left
  intro j mem
  have small := List.mem_range.mp mem
  rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg UInt8.ofBitVec (code _ (by omega))

theorem keccak_schedule {inner : BorrowScope} {start : Nat}
    (run : ScheduledExecution base a (Discv5.Hash.X86_64.noPeer inner) start s events out)
    (df : s.flags.df = false)
    (env : Environment outer)
    (code : ∀ j < 1984, outer.protected (base + BitVec.ofNat 64 j))
    (owned : ∀ e ∈ events, AllowedEvent outer e)
    (tick : Nat) (memory : Mem) (same : KeepsBorrowed outer s.mem.read memory.read) :
    ∃ final, ScheduledExecution base a env tick {s with mem := memory} events {out with mem := final} ∧
      KeepsBorrowed outer out.mem.read final.read := by
  induction run generalizing tick memory with
  | nil => exact ⟨memory, .nil _ _, same⟩
  | @step start s out i tail accesses live known fetched observe rights _ _ ih =>
    let current := {s with mem := memory}
    let incoming := env.memory tick current
    have kept : KeepsBorrowed outer s.mem.read incoming.read := same.trans (env.keeps tick current)
    have access := owned _ List.mem_cons_self
    have read : ReadsAgree accesses s.mem incoming := fun p h => kept p (access.1 _ (.inr h))
    have ready := intact_fetch (s := s) (m := incoming) (fun j h => kept _ (code j h)) fetched
    obtain ⟨effect, _, writes, exactStep⟩ := modeled_memory_effect i s incoming accesses known live df observe read
    have after : KeepsBorrowed outer (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [writes]
      exact effect.keeps kept
    have dfAfter : (X86.step i s).flags.df = false :=
      (congrArg (fun p => p.2.2.2.2.2) (modeled_platform i s known live df)).trans df
    obtain ⟨final, rest, done⟩ := ih dfAfter (fun e h => owned e (List.mem_cons_of_mem _ h))
      (tick + 1) (effect.apply incoming) after
    refine ⟨final, .step live known ready (by simpa only [localAccesses_overlay] using observe) rights
      (borrow_accesses_race_free _ _ _ access (env.permitted tick current)) ?_, done⟩
    change ScheduledExecution base a env (tick + 1) (X86.step i {s with mem := incoming}) tail _
    rw [exactStep]
    exact rest

end Discv5.ENRDecode.X86_64
