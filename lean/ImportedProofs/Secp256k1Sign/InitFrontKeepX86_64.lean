import ImportedProofs.Secp256k1Sign.InitSignRunX86_64
import ImportedProofs.Secp256k1Sign.InitOutsideStores

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)

set_option maxRecDepth 45000
set_option maxHeartbeats 4000000
attribute [local irreducible] reference nodeId

variable {s : Cpu} {f : Frame} {p : LeafPlan f} {a : Config} {d : Fn} {label : SeedLabel}
    {z : FrontStates} {tr : FrontTrace} {q : Address} {n : Nat}

structure FrontSpace (p : LeafPlan f) (label : SeedLabel) (a : Config) (z : FrontStates)
    (q : Address) (n : Nat) : Prop where
  key : OutsideKey p q n
  point : OutsidePoint p z.secret q n
  hash : OutsideDigest p (atHash z.expand) q n
  seed : OutsideSeed p label (atSeed z.hash a) q n

theorem Front.limits (h : Front p label s a d z tr) (access : FrontAccess p label s a)
    (off : OutsideStage p q n) :
    ∀ i < n, window (atSeed z.hash a).mem.read q i = window z.hash.mem.read q i := by
  have env := access.entropy _ _ _ h.first _ _ _ _ h.point
  have input := h.point.ready_limits h.entropy.hash env.stage env.separate
  have post := h.entropy.hash.post
  obtain ⟨_,_,_,mem,_⟩ := post.pos.reseed_call input post.data
  intro i hi
  have sep : ApartStage (q + BitVec.ofNat 64 i) f.stage := off.separate i hi
  change (byteView (atSeed z.hash a).mem).read8 _ = (byteView z.hash.mem).read8 _
  rw [atSeed,mem,shortStores,Crypto.ARM64.Imported.read8_write8,if_neg (show q + BitVec.ofNat 64 i ≠ f.stage + 2088 from sep 2088 (by decide))]
  exact sep.limits _ a

theorem Front.timers (h : Front p label s a d z tr) (access : FrontAccess p label s a)
    (off : OutsideStage p q n) :
    ∀ i < n, window (atIdentity z.seed).mem.read q i = window z.seed.mem.read q i := by
  have env := access.entropy _ _ _ h.first _ _ _ _ h.point
  have config := h.point.seed_config h.entropy.hash env.stage env.separate
  have space := (env.seed _ _ h.entropy.hash).1
  have seed := h.entropy.seed
  have cfg : Slice (byteView z.seed.mem) f.config 152 a.byte :=
    fun i hi => (seed.kept space.config space.frame i hi).trans (config i hi)
  obtain ⟨r,run⟩ := seed.call
  obtain ⟨pos,_⟩ := run.resume seed.site.sitePC seed.site.dst
  obtain ⟨clock,writes⟩ := pos.clock cfg
  obtain ⟨_,same,_⟩ := clock.identity_call
  intro i hi
  have sep : ApartStage (q + BitVec.ofNat 64 i) f.stage := off.separate i hi
  change (byteView (atIdentity z.seed).mem).read8 _ = (byteView z.seed.mem).read8 _
  rw [atIdentity,same,writes]
  exact sep.timers _ a

theorem Front.kept (h : Front p label s a d z tr) (access : FrontAccess p label s a)
    (off : FrontSpace p label a z q n) :
    ∀ i < n, window (atIdentity z.seed).mem.read q i = window (startCPU s).mem.read q i := by
  have stage := off.key.stage
  intro i hi
  rw [h.timers access stage i hi,h.entropy.seed.kept stage off.seed i hi,h.limits access stage i hi,
    h.entropy.hash.kept stage.link off.hash i hi,h.point.kept stage off.point i hi]
  obtain ⟨pos,mem,_⟩ := key_valid h.first.result.pos h.first.result.result h.scalar p.rejectPC
  obtain ⟨_,copy,_⟩ := pos.copy_call
  rw [atSecret,copy,mem]
  exact h.first.kept off.key i hi

theorem Front.pool (h : Front p label s a d z tr) (access : FrontAccess p label s a)
    (off : FrontSpace p label a z f.pool labels.length)
    (apart : ∀ i < labels.length, Outside s (f.pool + BitVec.ofNat 64 i))
    (pool : Pool s.mem.read f.pool) : Pool (atIdentity z.seed).mem.read f.pool :=
  fun i hi => (h.kept access off i hi).trans ((access.launch.outside _ (apart i hi)).trans (pool i hi))

end Discv5.Init.X86_64
