import ImportedProofs.Secp256k1Sign.WhoParties

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open SendMessage (Within Changes)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 1550000
set_option maxRecDepth 28000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference

variable {i : Input} {j : Nat} {m n t a b : Memory} {r : Region} {p rc : Address}
    {u : Vector UInt8 33}

theorem Move.exit (h : Move i m n r p) (dst : Within r i.layout.scratch)
    (keep : ∀ q, held i q → t.read8 q = n.read8 q) : Move i m t r p := by
  refine ⟨?_,fun q seen away => (keep q seen).trans (h.rest q seen away)⟩
  intro k hk
  have hit := caller_region_contains_offset _ dst.1 k hk
  exact (keep _ (.inr (dst.2 _ hit))).trans (h.bytes k hk)

/-- The two identity copies are complete and the scalar, peer point,
challenge and long-term signing data remain in their original buffers. -/
structure Prepared (i : Input) (j : Nat) (u : Vector UInt8 33) (m : Memory) : Prop where
  inputs : Material i j m
  state : Consumed i m
  signing : ∀ n, Changes (held i) m n (keyBuffers i j).output.Contains → SignData i j u n

theorem Ready.prepared (h : Ready i j u m) (v : i.layout.Valid i.send)
    (w : waiting i = some j) (g : Consumed i m)
    (left : Move i m n (localArea i) i.layout.sourceId.base)
    (right : Move i n t (remoteArea i) (request i j))
    (last : ∀ q, held i q → a.read8 q = t.read8 q) : Prepared i j u a := by
  have tail := right.exit (loan v w).second last
  exact ⟨h.derive v w left tail,g.copies v left tail,fun _ => h.sign v w left tail⟩

theorem Prepared.result (h : Prepared i j u a) (v : i.layout.Valid i.send)
    (sub : Within r i.layout.stack) (out : DeriveKeys.Outcome (keyBuffers i j) r a b rc) :
    Consumed i b ∧ Derived i j b rc ∧ SignData i j u b := by
  have keep := derive_frame v sub out
  exact ⟨h.state.derived v keep,h.inputs.outcome out,h.signing _ keep⟩

theorem Derived.rejected (h : Derived i j m rc) (g : Consumed i m)
    (w : waiting i = some j) (key : publicKey (ephemeral i) = some u) (bad : rc ≠ 0) :
    reference i = [.advance (i.send.start + 1)] ∧
    m.read64 i.layout.cursor.base = i.send.start + 1 ∧
    ∀ p, i.layout.stateArea.Contains p → ¬i.layout.cursor.Contains p → m.read8 p = i.mem.read8 p := by
  have fail : DeriveKeys.reference (derivation i j) = none := by
    cases d : DeriveKeys.reference (derivation i j) with
    | none => rfl
    | some _ => exact False.elim (bad (h.valid.mpr (by rw [d]; rfl)))
  exact ⟨failed_derivation w key fail,g.rejected⟩

theorem Signed.rejected {keys : SessionKeys} (h : Signed i u m n rc) (g : Consumed i n)
    (w : waiting i = some j) (key : publicKey (ephemeral i) = some u)
    (ok : DeriveKeys.reference (derivation i j) = some keys) (bad : rc ≠ 0) :
    reference i = [.advance (i.send.start + 1)] ∧
    n.read64 i.layout.cursor.base = i.send.start + 1 ∧
    ∀ p, i.layout.stateArea.Contains p → ¬i.layout.cursor.Contains p → n.read8 p = i.mem.read8 p := by
  refine ⟨?_,g.rejected⟩
  cases d : IDSign.reference (signing i u) with
  | error _ => exact failed_signature w key ok d
  | ok _ => exact False.elim (bad (h.ok.mpr (by rw [d]; rfl)))

end Discv5.OnWhoareyou
