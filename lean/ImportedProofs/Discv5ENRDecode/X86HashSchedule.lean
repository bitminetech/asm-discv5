import ImportedProofs.Discv5ENRDecode.X86KeccakOverlay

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

open Crypto.Keccak256.X86_64 (ScheduledExecution)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Hash.X86_64 (keccak_child_state)

def HashSchedule (base sha keccak : Val) (env : Environment outer) (tick : Nat)
    (s : Cpu) (n : Nat) (events : List Event) (out : Cpu) : Prop :=
  let first := Discv5.Hash.X86_64.prefixEvents base sha keccak s n
  ∃ entered middle auth, LocalSchedule base env tick s first entered ∧
    ScheduledExecution keccak auth env (tick + first.length) entered events middle ∧
    LocalSchedule base env (tick + first.length + events.length) middle (finalEvents base s) out

theorem HashRun.schedule (run : HashRun base sha keccak sw kw a s out n events)
    (selected : s.regs.get .rcx = 1#64) (rights : ScopedAuthority outer a)
    (env : Environment outer) (tick : Nat) (memory : Mem)
    (same : KeepsBorrowed outer s.mem.read memory.read) :
    ∃ final, HashSchedule base sha keccak env tick {s with mem := memory} n events {out with mem := final} ∧
      KeepsBorrowed outer out.mem.read final.read := by
  have held (p : Val) (h : (scope s n base sha keccak).protected p) :=
    rights.read p (run.entry.readable p h)
  have wrapper (j : Nat) (fit : j < Discv5.Hash.X86_64.extent) :
      outer.protected (base + BitVec.ofNat 64 j) :=
    held _ (.inl (.inr (.inr (.inl (caller_region_contains_offset _ run.entry.regions.codeValid j fit)))))
  have image (j : Nat) (fit : j < 1984) : outer.protected (keccak + BitVec.ofNat 64 j) :=
    held _ (.inl (.inr (.inr (.inr (.inr (caller_region_contains_offset _ run.entry.regions.keccakValid j fit))))))
  have granted (e : Event) (mem : e ∈ allEvents base sha keccak s n events) : AllowedEvent outer e := by
    obtain ⟨read, write, release, protect⟩ := run.accesses e mem
    exact ⟨fun p h => held p (read p h),
      fun p h => rights.write p (run.entry.writable p (write p h)), release, protect⟩
  obtain ⟨prepared, middle, ready, first, child, tail⟩ := run.segments
  let pos := tick + (Discv5.Hash.X86_64.prefixEvents base sha keccak s n).length
  obtain ⟨enterMem, prefixRun, atCall⟩ := first.schedule env wrapper (fun e h =>
    granted e (List.mem_append_left _ (List.mem_append_left _ h))) tick memory same
  cases child with
  | sha choice _ => exact False.elim ((by decide : (1#64 : Val) ≠ 0#64)
      ((ready.choice.trans selected).symm.trans choice))
  | keccak choice path =>
    rw [keccak_child_state _ _ _ _ choice] at prefixRun atCall path
    obtain ⟨childMem, body, after⟩ := keccak_schedule path ready.forward env image
      (fun e h => granted e (List.mem_append_left _ (List.mem_append_right _ h))) pos enterMem atCall
    obtain ⟨last, finish, kept⟩ := tail.schedule env wrapper
      (fun e h => granted e (List.mem_append_right _ h)) (pos + events.length) childMem after
    exact ⟨last, ⟨_, _, _, prefixRun, body, finish⟩, kept⟩

end Discv5.ENRDecode.X86_64
