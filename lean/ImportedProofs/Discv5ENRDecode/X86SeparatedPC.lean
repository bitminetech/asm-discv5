import ImportedProofs.Discv5ENRDecode.X86HashRun
import ImportedProofs.Discv5ENRDecode.X86VerifyInvoke
import ImportedProofs.Discv5ENRDecode.X86Copied
import ImportedProofs.Discv5ENRDecode.X86ZeroCall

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

def NoSite {I : Type} (image : Family I) (stop : Val) :=
  ∀ r, Crypto.X86_64.FieldReplay.decodeAt (image.decoder r) (image.bytes r)
    (stop - image.address r).toNat = none

/-- The external caller's continuation is outside the instruction sites of
    each of the linked images, including both dispatch destinations. -/
structure ExternalPC (base : Val) (layout : LinkLayout) (a : Authority) (sha keccak stop : Val) : Prop where
  wrapper : NoSite (family base layout) stop
  point : NoSite (pointFamily (pointBase base layout)) stop
  verify : NoSite (fullFamily (verifyBase base layout)) stop
  helper : ¬a.executable stop
  zero : (stop - (base + BitVec.ofInt 64 (-944))).toNat ∉ Discv5.Zero.X86_64.offsets
  copy : ∀ e : Edge, (stop - (base + BitVec.ofInt 64 (e.destinationOffset layout))).toNat ∉ Discv5.Copy.X86_64.offsets
  hash : (stop - hashBase base).toNat ∉ Discv5.Hash.X86_64.offsets
  shaCode : Crypto.X86_64.codeEnd ≤ (stop - sha).toNat
  keccakCode : Crypto.Keccak256.X86_64.decodeAt (stop - keccak).toNat = none

def AvoidsPC (stop : Val) (ops : List Event) := ∀ op ∈ ops, op.1 ≠ stop

theorem AvoidsPC.append {first last : List Event} (l : AvoidsPC stop first)
    (r : AvoidsPC stop last) : AvoidsPC stop (first ++ last) :=
  fun op seen => (List.mem_append.mp seen).elim (l op) (r op)

theorem NoSite.avoids {I : Type} {image : Family I} (outside : NoSite image stop)
    (path : LinkedReplay image a t ops u) : AvoidsPC stop ops := by
  induction path with
  | nil => intro _ hit; contradiction
  | @step t u r instr events data live fetch form seen access _ ih =>
    intro op hit
    rcases List.mem_cons.mp hit with rfl | rest
    · change t.rip ≠ stop
      intro eq
      change (Crypto.X86_64.FieldReplay.decodeAt (image.decoder r) (image.bytes r)
        (t.rip - image.address r).toNat).bind _ = some instr at fetch
      rw [eq, outside r] at fetch
      contradiction
    · exact ih op rest

theorem zero_avoids {entry ret : Val} {obs : List Discv5.Zero.X86_64.Observation}
    (outside : (stop - entry).toNat ∉ Discv5.Zero.X86_64.offsets)
    (path : Discv5.Zero.X86_64.Retires entry ret t obs u) :
    ∀ e ∈ obs, e.fetch ≠ stop := by
  induction path with
  | done => simp
  | @next t u i tail live running fetched _ ih =>
    intro op hit
    rcases List.mem_cons.mp hit with rfl | rest
    · have pc : (Discv5.Zero.X86_64.observe t i).fetch = t.rip := by
        unfold Discv5.Zero.X86_64.observe
        split <;> rfl
      rw [pc]
      intro eq
      unfold Discv5.Zero.X86_64.fetch at fetched
      change (if (t.rip - entry).toNat ∈ Discv5.Zero.X86_64.offsets then _ else none) = some i at fetched
      rw [if_neg (eq.symm ▸ outside : (t.rip - entry).toNat ∉ Discv5.Zero.X86_64.offsets)] at fetched
      contradiction
    · exact ih op rest

theorem copy_avoids {entry ret : Val} {obs : List Discv5.Copy.X86_64.Observation}
    (outside : (stop - entry).toNat ∉ Discv5.Copy.X86_64.offsets)
    (path : Discv5.Copy.X86_64.Retires entry ret t obs u) :
    ∀ e ∈ obs, e.fetch ≠ stop := by
  induction path with
  | done => simp
  | @next t u i tail live running fetched _ ih =>
    intro op hit
    rcases List.mem_cons.mp hit with rfl | rest
    · have pc : (Discv5.Copy.X86_64.observe t i).fetch = t.rip := by
        unfold Discv5.Copy.X86_64.observe
        split <;> (try split) <;> rfl
      rw [pc]
      intro eq
      unfold Discv5.Copy.X86_64.fetch at fetched
      change (if (t.rip - entry).toNat ∈ Discv5.Copy.X86_64.offsets then _ else none) = some i at fetched
      rw [if_neg (eq.symm ▸ outside : (t.rip - entry).toNat ∉ Discv5.Copy.X86_64.offsets)] at fetched
      contradiction
    · exact ih op rest

end Discv5.ENRDecode.X86_64
