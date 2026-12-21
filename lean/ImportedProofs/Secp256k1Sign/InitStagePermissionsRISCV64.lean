import ImportedProofs.Secp256k1Sign.InitTextRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)

set_option maxRecDepth 49000
set_option maxHeartbeats 4400000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel} {s t u v last : CPU}
    {a : Config} {d : Fn} {z : StageStates} {tr : StageTrace}

theorem stored_permission (m : Arm64.Memory) (q k v : Address) :
    (m.write64 k v).perm q = m.perm q := by
  simp only [Arm64.Memory.write64,Crypto.ARM64.Imported.perm_write8]

variable {w : FrontStates} {xs : FrontTrace}

theorem Front.limits_permissions (h : Front p label s a d w xs) (access : FrontAccess p label s a) :
    KeepsX p w.hash (atSeed w.hash a) := by
  have env := access.entropy _ _ _ h.first _ _ _ _ h.point
  have input := h.point.ready_limits h.entropy.hash env.stage env.separate
  have post := h.entropy.hash.post
  obtain ⟨_,_,_,mem,_⟩ := post.pos.reseed_call input post.data
  intro i _
  dsimp only
  rw [atSeed,mem]
  simp only [limitStores,stored_permission]

theorem Front.timer_permissions (h : Front p label s a d w xs) (access : FrontAccess p label s a) :
    KeepsX p w.seed (atIdentity w.seed) := by
  have env := access.entropy _ _ _ h.first _ _ _ _ h.point
  have config := h.point.seed_config h.entropy.hash env.stage env.separate
  have space := (env.seed _ _ h.entropy.hash).1
  have seed := h.entropy.seed
  have cfg : Slice w.seed.mem f.config 152 a.byte :=
    fun i hi => (seed.kept space.config space.frame i hi).trans (config i hi)
  obtain ⟨r,last,run⟩ := seed.call
  have mapped (i : Fin 32) : p.layout.observed (f.stage + 112 + BitVec.ofNat 64 i.val) := by
    rw [BitVec.add_assoc,show (112 : Addr) = BitVec.ofNat 64 112 from rfl,← BitVec.ofNat_add]
    exact p.stage _ (by have := i.isLt;omega)
  obtain ⟨pos,_⟩ := run.resume seed.site.sitePC seed.site.dst mapped
  obtain ⟨clock,writes⟩ := pos.clock cfg
  obtain ⟨_,same,_⟩ := clock.identity_call
  intro i _
  dsimp only
  rw [atIdentity,same,writes]
  simp only [clockStores,stored_permission]

theorem SignRun.permissions {ts} (h : SignRun p s v a d ts)
    (off : ∀ {x} (r : SignLoan p h.site x), BorrowedOutside r.grant.scope r.grant.cpu f.base (size p)) :
    KeepsX p s (afterBuild v) := by
  obtain ⟨x,r,last,run,_⟩ := h.ran
  let call := h.site.mount r.grant r.cpu r.input
  obtain ⟨_,_,_,_,seen,_⟩ := run.1
  have frame := (seen.guarantees (call.entry r.env)).2.2.1
  apply KeepsX.cells
  intro i hi
  obtain ⟨prot,apart⟩ := off r i hi
  have keep := frame _ prot apart
  change (afterBuild v).mem.cells _ = r.grant.cpu.mem.cells _ at keep
  rw [r.cpu,invoke_memory] at keep
  exact keep

end Discv5.Init.RISCV64
