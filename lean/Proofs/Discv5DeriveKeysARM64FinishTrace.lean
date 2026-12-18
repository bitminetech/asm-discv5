import Proofs.Discv5DeriveKeysARM64ExpandPair

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State Program)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (Operation)
open Crypto.HMACSHA256.ARM64 (hmacLocal hmacExtra NativeExecution decodedEvents)

set_option maxHeartbeats 1200000

variable {s t u v : State} {layout : LinkLayout} {base : Address}
  {xs ys : List InstructionObservation}

theorem hash_trace {hash : Address} (run : NativeExecution hash s xs t) :
    FetchedTrace (program base layout) s xs t := by
  induction run with
  | nil => exact .nil _
  | @cons p i first last rest _ allowed live fetched _ ih =>
    have raw : (program base layout).fetchMem first.mem first.pc = some i := by
      unfold Program.fetchMem at fetched ⊢
      change (if false then none else _) = some i
      simp only [Bool.false_eq_true, if_false]
      split at fetched
      · contradiction
      · exact fetched
    have op : Operation i := by
      simp only [hmacLocal, Bool.or_eq_true] at allowed
      rcases allowed with normal | extra
      · exact .localStep ((Bool.or_eq_true _ _).mpr (.inl normal))
      · cases i <;> simp only [hmacExtra, Bool.false_eq_true] at extra
        all_goals first | exact .call _ | exact .localStep ((Bool.or_eq_true _ _).mpr (.inr rfl))
    exact .cons op live raw ((wrapper_eval base layout i first).symm ▸ ih)

theorem FetchedTrace.until_blocked {p : Program}
    (one : FetchedTrace p s xs t) (two : FetchedTrace p s ys u)
    (first : t.mem.canExec t.pc 4 = false) (second : u.mem.canExec u.pc 4 = false) :
    xs = ys ∧ t = u := by
  have impossible {q : State} {i : Arm64.Instr} (off : q.mem.canExec q.pc 4 = false)
      (on : p.fetchMem q.mem q.pc = some i) : False := by
    simp [Program.fetchMem, off] at on
  induction one generalizing u ys with
  | nil =>
    cases two with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ code _ => exact (impossible first code).elim
  | cons _ _ code _ ih =>
    cases two with
    | nil => exact (impossible second code).elim
    | cons _ _ code' more =>
      cases Option.some.inj (code.symm.trans code')
      obtain ⟨rfl, rfl⟩ := ih more first second
      exact ⟨rfl, rfl⟩

structure Wrapper (layout : LinkLayout) (s : State) : Prop where
  loaded : (image layout s.pc).CodeLoaded s.mem
  separate : safeText s (image layout s.pc)
  apart : (buffers s).output.Disjoint ⟨(image layout s.pc).base, (image layout s.pc).code.length⟩
  external : s.mem.canExec (s.readReg64 .lr) 4 = false

theorem Wrapper.last {code} (w : Wrapper layout s)
    (out : Outcome (buffers s) (stack s) s.mem t.mem code) :
    (image layout s.pc).CodeLoaded t.mem := by
  obtain ⟨aligned, fit, bytes⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp w.loaded
  refine Crypto.ARM64.Imported.codeLoaded_iff.mpr ⟨aligned, fit, ?_⟩
  intro j hj
  have hit := Crypto.ARM64.Imported.caller_region_contains_offset
    ⟨(image layout s.pc).base, (image layout s.pc).code.length⟩ fit j hj
  have eq := out.outside _ (fun h => w.separate _ ⟨h, hit⟩) (fun _ h => w.apart _ ⟨h, hit⟩)
  obtain ⟨byte, perm, notLazy⟩ := bytes j hj
  refine ⟨(Crypto.ARM64.Imported.read8_of_cell _ eq).trans byte, ?_, ?_⟩
  · unfold Arm64.Memory.perm; rw [eq]; exact perm
  · unfold Arm64.Memory.isLazyFree; rw [eq]; exact notLazy

theorem Wrapper.finish (w : Wrapper layout s) (initial : Admitted layout s)
    (ready : ReadyToLeave s t) (forward : Forward s.mem t.mem) :
    FetchedTrace (program s.pc layout) t (decodedEvents leave t) (runDecoded leave t) ∧
      (runDecoded leave t).mem.canExec (runDecoded leave t).pc 4 = false := by
  obtain ⟨_, pc, _, _, mem, live⟩ :=
    restore_abi ready.stack ready.spills (initial.grants.exit initial.geometry ready.stack forward)
  have last := (body_decoded layout).2.2.2.2.2.2.2.2.2
  refine ⟨fragment_trace last ready.pc (w.last ready.outcome) (live.trans ready.live), ?_⟩
  rw [mem, pc, forward.executable, w.external]

def ending (v : State) :=
  decodedEvents publishCode v ++ decodedEvents leave (successTail v)

theorem ending_length (v : State) : (ending v).length = 14 := by
  rw [ending, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length,
    Crypto.HMACSHA256.ARM64.decodedEvents_length]
  rfl

theorem Wrapper.success (w : Wrapper layout s) (initial : Admitted layout s)
    (active : Active s v) (pc : v.pc = s.pc + 312#64)
    (done : Published v (written v)) (ready : ReadyToLeave s (successTail v)) :
    FetchedTrace (program s.pc layout) v (ending v) (runDecoded leave (successTail v)) ∧
      (runDecoded leave (successTail v)).mem.canExec (runDecoded leave (successTail v)).pc 4 = false := by
  have check := (body_decoded layout).2.2.2.2.2.2.2.2.1
  have loaded := transferText w.separate w.loaded active.outside
  have start := fragment_trace check pc loaded (done.live.trans active.live)
  obtain ⟨finish, last⟩ := w.finish initial ready (active.progress.trans done.forward)
  exact ⟨start.append finish, last⟩

end Discv5.DeriveKeys.ARM64
