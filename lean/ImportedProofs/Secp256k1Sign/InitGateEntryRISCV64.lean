import ImportedProofs.Secp256k1Sign.InitGateSeedRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 4900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}
variable {q : Boot g label a} {xs : History} {ys : Callees}

theorem Gate.entry {r : EntryLoan g e s} {tr} (h : Gate q xs ys s e r.m)
    (env : Hardware q) (sel : e = .identity ∨ e = .publicEntry) (run : EntryRun r t tr) :
    Reached q (xs ++ [(.call e,s)]) (ys ++ [.entry tr]) t := by
  have text := run.outside q.text.first.key.stage (env.entry h sel).1
  have same := run.permissions
  obtain ⟨_,val,pr,rfl⟩ := run.run
  exact h.release (.entry r sel run.entry val pr) pr.mapped same text

theorem Gate.network {r : EndpointLoan g .endpoint s} {tr} (h : Gate q xs ys s .endpoint r.m)
    (env : Hardware q) (run : EndpointRun r t tr) :
    Reached q (xs ++ [(.call .endpoint,s)]) (ys ++ [.network tr]) t := by
  have text := run.outside q.text.first.key.stage (env.endpoint h).1
  have same := run.permissions
  obtain ⟨_,val,pr,rfl⟩ := run.run
  exact h.release (.endpoint r run.entry val pr) pr.mapped same text

variable {z : FrontStates} {tr : FrontTrace}

theorem Seeded.identity (h : Seeded q d z tr) (hw : Hardware q) :
    ∃ r : EntryLoan g .identity (atIdentity z.seed),
      Gate q (frontHistory q z ++ [(.args .identity,z.seed)]) (frontCallees tr)
        (atIdentity z.seed) .identity r.m := by
  have front := h.front
  have pt := front.point
  have hashed := front.entropy.hash
  have seed := front.entropy.seed
  have env := q.access.stage.front.entropy _ _ _ front.first _ _ _ _ pt
  have config := pt.seed_config hashed env.stage env.separate
  have space := (env.seed _ _ hashed).1
  have cfg : Slice z.seed.mem f.config 152 a.byte :=
    fun i hi => (seed.kept space.config space.frame i hi).trans (config i hi)
  obtain ⟨r,m,run⟩ := seed.call
  have mapped (i : Fin 32) : p.layout.observed (f.stage + 112 + BitVec.ofNat 64 i.val) := by
    rw [BitVec.add_assoc,show (112 : Addr) = BitVec.ofNat 64 112 from rfl,← BitVec.ofNat_add]
    exact p.stage _ (by have := i.isLt;omega)
  have afterSeed := (run.resume seed.site.sitePC seed.site.dst mapped).1
  have args := h.reached.step hw.toPlatform (.args .identity) ⟨afterSeed,cfg⟩ rfl
  have eq : runBlock z.seed a (.args .identity) = atIdentity z.seed := by
    change evalArgs (timers ++ identityArgs) z.seed = _
    rw [evalArgs,List.foldl_append]
    rfl
  rw [eq] at args
  obtain ⟨_,jump⟩ := args.jump hw.toPlatform front.entropy.ready.sitePC
  obtain ⟨_,loan,rfl⟩ := hw.entry jump (.inl rfl)
  exact ⟨loan,jump⟩

end Discv5.Init.RISCV64
