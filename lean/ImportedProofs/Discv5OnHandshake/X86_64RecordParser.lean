import ImportedProofs.Discv5OnHandshake.X86_64SignatureReturn

namespace Discv5.ENRDecode.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch loaded)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)

set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

variable {base : Val} {layout : LinkLayout} {s t u v : Cpu} {a b : Authority}
  {xs ys : List Event} {n m : Nat}

open Rlp.X86_64 (runUntilReturn stepLoaded Schedule)

private theorem successful_step {allow other : Rlp.X86_64.Access → Bool}
    {x y : Rlp.X86_64.Form × Rlp.X86_64.Event × Cpu}
    (left : stepLoaded base allow s = some x) (right : stepLoaded base other s = some y) :
    x = y := by
  unfold stepLoaded at left right
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨_,_,k⟩ := Option.bind_eq_some_iff.mp right
  obtain ⟨⟨f,l⟩,found,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨g,r⟩,seen,k⟩ := Option.bind_eq_some_iff.mp k
  cases Option.some.inj (found.symm.trans seen)
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,k⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,k⟩ := Option.bind_eq_some_iff.mp k
  exact (Option.some.inj h).symm.trans (Option.some.inj k)

private theorem same_parser_run {allow other : Rlp.X86_64.Access → Bool}
    {sched : Schedule} {depth tick : Nat} {x y : Cpu × List Rlp.X86_64.Event}
    (left : runUntilReturn base allow sched n depth tick s = some x)
    (right : runUntilReturn base other sched m depth tick s = some y) :
    x = y := by
  induction n generalizing m s depth tick x y with
  | zero => simp [runUntilReturn] at left
  | succ n ih =>
    cases m with
    | zero => simp [runUntilReturn] at right
    | succ m =>
      rw [runUntilReturn] at left right
      obtain ⟨⟨f,e,next⟩,a,h⟩ := Option.bind_eq_some_iff.mp left
      obtain ⟨⟨g,d,later⟩,b,k⟩ := Option.bind_eq_some_iff.mp right
      cases successful_step a b
      dsimp only at h k
      split at h <;> rename_i branch
      · rw [if_pos branch] at k
        exact (Option.some.inj h).symm.trans (Option.some.inj k)
      · rw [if_neg branch] at k
        obtain ⟨⟨t,es⟩,c,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨u,fs⟩,d,k⟩ := Option.bind_eq_some_iff.mp k
        cases ih c d
        exact (Option.some.inj h).symm.trans (Option.some.inj k)

theorem parser_return {p : Rlp.Baseline.Placement} {es fs : List Rlp.Baseline.Event}
    (left : Discv5.RLPDecode.X86.target.run p a idle n s = some (t,es))
    (right : Discv5.RLPDecode.X86.target.run p b idle m s = some (u,fs)) :
    t = u ∧ es = fs := by
  change Rlp.X86_64.scheduledRun _ _ _ _ _ = _ at left right
  unfold Rlp.X86_64.scheduledRun at left right
  obtain ⟨v,h,r⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨w,k,q⟩ := Option.map_eq_some_iff.mp right
  cases same_parser_run h k
  exact Prod.mk.inj (r.symm.trans q)

end Discv5.ENRDecode.X86_64
