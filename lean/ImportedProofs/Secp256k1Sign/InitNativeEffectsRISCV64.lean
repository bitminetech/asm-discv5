import ImportedProofs.Secp256k1Sign.InitTrailRISCV64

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

open Discv5.Reseed.RISCV64 (NativeEffects TranslatedMemory applyPeer_effects frame_widen)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace)

variable {layout : TranslatedMemory} {ordinary : Addr → Prop}

theorem scalar_effects {peers events asts}
    (h : UserPeerTrace layout ordinary m peers events asts n) : NativeEffects m n := by
  induction h with
  | nil => exact .refl _
  | cons _ _ _ _ _ _ _ _ _ _ _ _ effects _ ih =>
    exact ((applyPeer_effects _ _).trans effects).trans ih

structure CommonRAM (g : TablePlan p) (label : SeedLabel) : Prop where
  copy : p.copy.ordinary = p.ordinary
  table : g.place.ordinary = p.ordinary
  seed : label = p.ordinary

theorem Preserved.trans {o} (x : Preserved ordinary m n) (y : Preserved ordinary n o) :
    Preserved ordinary m o := ⟨x.system.trans y.system,x.frame.trans y.frame,x.effects.trans y.effects⟩

theorem Child.preserved {ev} (run : Child g label a s e m ev t n)
    (same : CommonRAM g label) : Preserved p.ordinary m n := by
  cases run with
  | zero _ _ _ _ out => exact ⟨out.system,out.ram,out.effects⟩
  | copy _ _ _ _ out => exact ⟨out.system,same.copy ▸ out.ram,out.effects⟩
  | derive _ _ ram k =>
    obtain ⟨_,path⟩ := k.ran.retirements
    exact ⟨k.post.system,ram ▸ k.post.metadata,scalar_effects path⟩
  | expand _ native =>
    obtain ⟨_,path⟩ := native.trace
    exact ⟨native.system,native.ram,scalar_effects path⟩
  | digest _ h =>
    exact ⟨h.2.2.1,same.copy ▸ h.2.2.2.1,Discv5.Hash.RISCV64.HashNativeRun.nativeEffects h.1⟩
  | seed _ h => exact ⟨h.system,same.seed ▸ h.frame,h.effects⟩
  | entry _ _ _ _ out | endpoint _ _ _ out =>
    exact ⟨out.system,same.table ▸ out.ram,out.effects⟩
  | @sign d x v tr last site r h =>
    obtain ⟨_,_,_,_,seen,_⟩ := h.1
    have result := (seen.guarantees ((site.mount r.grant r.cpu r.input).entry r.env)).2.1
    exact ⟨result.2.2.1,same.copy ▸ result.2.2.2.1,result.2.2.2.2⟩

theorem Trail.preserved (run : Trail q xs ys s m) (same : CommonRAM g label) :
    Preserved p.ordinary q.native m := by
  induction run with
  | start => exact ⟨fun _ _ => rfl,RAMFrame.refl _ _,.refl _⟩
  | localStep _ _ _ _ ran _ _ ih => exact ih.trans ran.1
  | call _ _ jump _ child _ _ ih => exact (ih.trans jump.1).trans (child.preserved same)

end Discv5.Init.RISCV64
