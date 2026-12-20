import ImportedProofs.Secp256k1Sign.FetchX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Crypto.X86_64 (Environment Event)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.Secp256k1.Sign.X86_64 (DigestScheduled Interleaved destination)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 30000
set_option maxHeartbeats 4600000

def Away (stop : Val) (trace : List Event) := ∀ e ∈ trace, e.1 ≠ stop

variable {stop base : Val} {o : BorrowScope} {env : Environment o}
    {a : Authority} {tick : Nat} {s out : Cpu} {events : List Event}

theorem Away.append {x y : List Event} (left : Away stop x) (right : Away stop y) :
    Away stop (x ++ y) :=
  fun e h => (List.mem_append.mp h).elim (left e) (right e)

theorem Away.sha (off : ¬ImagePC base Crypto.X86_64.codeEnd stop)
    (ran : Crypto.X86_64.ScheduledExecution base env tick s events out) : Away stop events :=
  fun e seen eq => off (eq ▸ sha_pc ran e seen)

theorem Away.hash (off : ¬ImagePC base Crypto.X86_64.codeEnd stop)
    (ran : FinishHashScheduled false base env tick s events out) : Away stop events := by
  cases ran with
  | scalar _ run => exact Away.sha off run
  | accelerated bad _ => contradiction

theorem routine_pc {r : Routine} {i : Instr} {pc : Val} {read : Val → BitVec 8}
    (hit : r.fetch (Crypto.HMACSHA256.X86_64.decodeAt r) Instr.len base pc read = some i) : ImagePC base r.image.size pc := by
  unfold Crypto.HMACSHA256.Routine.fetch at hit
  obtain ⟨_,first,_⟩ := Option.bind_eq_some_iff.mp hit
  apply image_pc
  by_contra bad
  simp [guard] at first
  exact bad first

theorem Away.profile {r : Routine} (off : ¬ImagePC base r.image.size stop)
    (ran : ProfileScheduledSteps r base a env tick s events out) : Away stop events := by
  induction ran with
  | nil => exact fun _ h => nomatch h
  | cons fetched _ _ _ _ _ _ _ ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | after
    · exact fun eq => off (eq ▸ routine_pc fetched)
    · exact ih e after

structure MacApart (base stop : Val) : Prop where
  localCode : ∀ r ∈ localBodies, ¬ImagePC (routineAddress base r) r.image.size stop
  sha : ¬ImagePC (shaAddress base) Crypto.X86_64.codeEnd stop
  keyCode : ¬ImagePC (routineAddress base key) (Crypto.HMACSHA256.KeyProfile.x86Key .linux false).image.size stop
  keySHA : ¬ImagePC (relocatedKeyTarget .linux false (routineAddress base key)) Crypto.X86_64.codeEnd stop
  finishCode : ¬ImagePC (routineAddress base finish)
    (Crypto.HMACSHA256.FinishProfile.x86Finish .linux false).image.size stop
  finishSHA : ¬ImagePC (Crypto.HMACSHA256.FinishProfile.x86SHATarget .linux false
    (routineAddress base finish)) Crypto.X86_64.codeEnd stop

theorem MacApart.local_run (apart : MacApart base stop)
    (ran : Crypto.HMACSHA256.X86_64.LinkedSchedule base a env tick s events out) : Away stop events := by
  induction ran with
  | nil => exact fun _ h => nomatch h
  | localStep step _ _ ih =>
    intro e seen
    rcases List.mem_cons.mp seen with rfl | after
    · cases step with
      | localStep body fetched _ _ _ _ _ => exact fun eq => apart.localCode _ body (eq ▸ routine_pc fetched)
    · exact ih e after
  | hash run _ ih => exact (Away.sha apart.sha run).append ih

theorem MacApart.key_run {src : Cpu} {n : Nat} (apart : MacApart base stop)
    (ran : EntryKeyScheduled false .linux (routineAddress base key) src n a env tick s events out) :
    Away stop events := by
  rcases ran with simple | ⟨_,_,_,_,_,first,digest,last,rfl⟩
  · exact Away.profile apart.keyCode simple
  · exact ((Away.profile apart.keyCode first).append (Away.hash apart.keySHA digest)).append
      (Away.profile apart.keyCode last)

theorem MacApart.finish_run {src : Cpu} {n : Nat} (apart : MacApart base stop)
    (ran : EntryFinishScheduled false .linux (routineAddress base finish) src n a env tick s events out) :
    Away stop events := by
  obtain ⟨_,_,_,_,_,_,_,_,_,first,digest,middle,digest',last,rfl⟩ := ran
  exact ((((Away.profile apart.finishCode first).append (Away.hash apart.finishSHA digest)).append
    (Away.profile apart.finishCode middle)).append (Away.hash apart.finishSHA digest')).append
      (Away.profile apart.finishCode last)

theorem MacApart.digest_run (apart : MacApart base stop)
    (ran : DigestScheduled false .linux base 56 200 a env tick s events out) : Away stop events := by
  rcases ran with simple | ⟨_,_,_,_,_,_,_,_,_,_,_,first,norm,middle,finished,last,rfl⟩
  · exact apart.local_run simple
  · exact ((((apart.local_run first).append (apart.key_run norm)).append
      (apart.local_run middle)).append (apart.finish_run finished)).append (apart.local_run last)

end Discv5.IDSign.X86_64
