import ImportedProofs.Secp256k1Sign.InitStagePermissionsARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)

set_option maxRecDepth 49000
set_option maxHeartbeats 4400000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel} {s t u v last : State}
    {a : Config} {d : Fn} {z : StageStates} {tr : StageTrace}

theorem Transaction.body_text (h : Transaction g label s a d z last tr)
    (env : FrontAccess p label s a) (key : Text p z.front.key)
    (off : StageSpace g label a z.front z.table f.base (size p))
    (shared : ∀ {x} (r : SignLoan p h.run.sign.site x),
      BorrowedOutside r.grant.scope r.grant.cpu f.base (size p)) :
    Loaded p (bodyAt a z) body ∧ Text p (afterBuild z.sign) := by
  have front := h.run.front
  have pt := front.point
  have stage := off.front.key.stage
  obtain ⟨pos,mem,_⟩ := key_valid front.first.result.pos front.first.result.result front.scalar
  have checked : Text p (runDecoded keyTest z.front.key) := key.same mem
  have secret : Text p (atSecret z.front.key) := checked.same pos.copy_call.2.1
  obtain ⟨_,move⟩ := pt.move
  have expand : Text p (atExpand z.front.secret) := secret.kept
    ((move.permissions pt.initial.sitePC).trans (KeepsX.same (decompress_args z.front.secret).1.memory))
    (pt.initial.outside move stage)
  have copied : Text p z.front.secret :=
    expand.same (decompress_args z.front.secret).1.memory.symm
  have hash : Text p (atHash z.front.expand) := secret.forward
    (pt.permissions.trans (KeepsX.same (hash_args z.front.expand).1.memory)) expand (pt.kept stage off.front.point)
  have expanded : Text p z.front.expand :=
    hash.same (hash_args z.front.expand).1.memory.symm
  have hashed : Text p z.front.hash :=
    hash.kept (front.entropy.hash.permissions off.front.hash) (front.entropy.hash.kept off.front.hash)
  have limits : Text p (atSeed z.front.hash a) := hashed.kept (front.limits_permissions env) (front.limits env stage)
  have seeded : Text p z.front.seed :=
    limits.kept (front.entropy.seed.permissions off.front.seed) (front.entropy.seed.kept off.front.seed)
  have identity : Text p (atIdentity z.front.seed) := seeded.kept (front.timer_permissions env) (front.timers env stage)
  obtain ⟨r,first⟩ := h.run.table.identity
  obtain ⟨j,second⟩ := h.run.table.key
  obtain ⟨k,third⟩ := h.run.table.endpoint
  have id : Text p z.table.id := identity.kept
    (KeepsX.cells fun i hi =>
      (_root_.ARM64.discv5_entry_set.equal.reference _ _ _ first.entry first.run).2.2.2.2
        _ (off.table.identity i hi).1 (off.table.identity i hi).2)
    (first.outside off.table.identity)
  have pub : Text p (toPublic z.table.id) := id.same (At.public_call first.resume).2.1
  have compressed : Text p z.table.key := pub.kept
    (KeepsX.cells fun i hi =>
      (_root_.ARM64.discv5_entry_set.equal.reference _ _ _ second.entry second.run).2.2.2.2
        _ (off.table.publicEntry i hi).1 (off.table.publicEntry i hi).2)
    (second.outside off.table.publicEntry)
  have endpoint : Text p (toEndpoint z.table.key) := compressed.same (At.endpoint_call second.resume).2.1
  have network : Text p z.table.network := endpoint.kept
    (KeepsX.cells fun i hi =>
      (_root_.ARM64.discv5_set_endpoint.equal.reference _ _ _ third.entry third.run).1.2.2.2.outside
        _ (off.table.endpoint i hi).1 (off.table.endpoint i hi).2)
    (third.outside off.table.endpoint)
  have build : Text p (toBuild z.table.network) := network.same (At.build_call third.resume).2.1
  have signed : Text p (afterBuild z.sign) := build.kept (h.run.sign.permissions shared) (h.run.sign.kept shared)
  exact ⟨⟨checked,secret,copied,expand,expanded,hash,hashed,limits,seeded,identity,id,pub,
    compressed,endpoint,network,build,signed,trivial⟩,signed⟩

end Discv5.Init.ARM64
