import ImportedProofs.Discv5ENRDecode.X86Parsed
import RlpProofs.X86_64.Schedule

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

namespace Parser
open Rlp.X86_64 (Access Event permits permit_byte stepLoaded runUntilReturn stepLoaded_replay
  AccessWithin CpuAgrees sequential coreState scheduledRun scheduledRun_idle runUntilReturn_permits)
variable {outer : BorrowScope} {a : Authority}

theorem within {event : Event} (g : ScopedAuthority outer a)
    (allowed : event.accesses.all (permits a) = true) : AccessWithin outer.protected event := by
  intro access member lane small
  have grant := permit_byte (List.all_eq_true.mp allowed access member) _ (by
    apply List.mem_map.mpr
    exact ⟨lane, List.mem_range.mpr small, rfl⟩)
  cases access with
  | mk kind _ _ =>
    cases kind with
    | fetch => exact g.exec _ grant
    | read => exact g.read _ grant
    | write => exact .inr (g.write _ grant)

/-- The decoder's peer acts on the actual x86 CPU at each global tick.
    Transport the supplier's step-locality argument to this scheduler. -/
theorem replay {base : Val} {allowed : Access → Bool} (env : Environment outer)
    {fuel depth tick : Nat} {state other out : Cpu} {events : List Event}
    (serial : runUntilReturn base allowed sequential fuel depth tick state = some (out, events))
    (scope : ∀ event ∈ events, AccessWithin outer.protected event)
    (agrees : CpuAgrees outer.protected state other) (start : Nat) :
    ∃ changed, runUntilReturn base allowed env.memory fuel depth start other = some (changed, events) ∧
      CpuAgrees outer.protected out changed := by
  induction fuel generalizing depth tick state other out events start with
  | zero => contradiction
  | succ fuel ih =>
    rw [runUntilReturn.eq_2] at serial
    simp only [sequential] at serial
    cases step : stepLoaded base allowed state with
    | none => rw [step] at serial; contradiction
    | some retirement =>
      obtain ⟨form, event, next⟩ := retirement
      rw [step] at serial
      simp only [Bind.bind, Option.bind] at serial
      have prepared : CpuAgrees outer.protected state {other with mem := env.memory start other} :=
        ⟨agrees.1, fun p held => (agrees.2 p held).trans (env.keeps start other p held).symm⟩
      by_cases finished : form = .ret ∧ depth = 0
      · rw [if_pos finished] at serial
        change some (next, [event]) = some (out, events) at serial
        simp only [Option.some.injEq, Prod.mk.injEq] at serial
        obtain ⟨rfl, rfl⟩ := serial
        obtain ⟨changed, actual, same⟩ :=
          stepLoaded_replay step prepared (scope event List.mem_cons_self)
        refine ⟨changed, ?_, same⟩
        rw [runUntilReturn.eq_2, actual]
        simp only [Bind.bind, Option.bind, finished]
        rfl
      · rw [if_neg finished] at serial
        cases tail : runUntilReturn base allowed sequential fuel (form.depthAfter depth) (tick + 1) next with
        | none => rw [tail] at serial; contradiction
        | some final =>
          obtain ⟨last, rest⟩ := final
          rw [tail] at serial
          change some (last, event :: rest) = some (out, events) at serial
          simp only [Option.some.injEq, Prod.mk.injEq] at serial
          obtain ⟨rfl, rfl⟩ := serial
          obtain ⟨resumed, actual, same⟩ :=
            stepLoaded_replay step prepared (scope event List.mem_cons_self)
          obtain ⟨changed, following, equivalent⟩ :=
            ih tail (fun e member => scope e (List.mem_cons_of_mem _ member)) same (start + 1)
          refine ⟨changed, ?_, equivalent⟩
          rw [runUntilReturn.eq_2, actual]
          simp only [Bind.bind, Option.bind, finished, if_false, following]
          rfl

end Parser

end Discv5.ENRDecode.X86_64
