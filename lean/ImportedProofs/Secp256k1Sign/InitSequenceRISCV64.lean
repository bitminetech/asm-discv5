import ImportedProofs.Secp256k1Sign.InitSeedArgsRISCV64
import ImportedProofs.Secp256k1Sign.InitSetterAfterRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt StateInput)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Reseed.RISCV64 (VirtualState)

set_option maxRecDepth 40000
set_option maxHeartbeats 3300000
attribute [local irreducible] nodeId

variable {s t : CPU} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}

structure IdentitySite (f : Frame) (s : CPU) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .identity)
  root : s.reg 10 = f.stage
  key : s.reg 11 = f.pool
  nk : s.reg 12 = 2
  value : s.reg 13 = f.pool + 2
  nv : s.reg 14 = 2
  blank : Blank (stateAt s.mem f.stage) (start c d ByteArray.empty).fields

theorem SeedSite.identity {layout ordinary p which base m plan tr final}
    (h : SeedSite f s c d) (view : VirtualState layout m (invoke l f .reseed s))
    (visible : Visible layout f.stage 2096)
    (off : ∀ i < 2096, i < 112 ∨ 112 + 32 ≤ i →
      SeedApart layout p which base (invoke l f .reseed s) (f.stage + BitVec.ofNat 64 i))
    (r : Reseeding.Return layout ordinary p which base (invoke l f .reseed s) m c plan tr t final)
    (config : Slice t.mem f.config 152 c.byte) :
    IdentitySite f (evalArgs identityArgs (afterTimers t)) c d := by
  have mapped (i : Fin 32) : layout.observed (f.stage + 112 + BitVec.ofNat 64 i.val) := by
    rw [BitVec.add_assoc,show (112 : Addr) = BitVec.ofNat 64 112 from rfl,← BitVec.ofNat_add]
    exact visible _ (by have := i.isLt;omega)
  obtain ⟨pos,digest⟩ := r.resume h.sitePC h.dst mapped
  have frame := r.stable view visible off
  obtain ⟨done,mem⟩ := At.clock pos config
  obtain ⟨sitePC,kept,root,key,nk,value,nv⟩ := done.identity_call
  refine ⟨sitePC,root,key,nk,value,nv,?_⟩
  rw [kept,mem]
  exact timers_ready h.data digest frame

structure PublicSite (f : Frame) (s : CPU) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .publicEntry)
  root : s.reg 10 = f.stage
  key : s.reg 11 = f.pool + 24
  nk : s.reg 12 = 9
  value : s.reg 13 = f.stage + 32
  nv : s.reg 14 = 33
  table : PartialTable s.mem f.stage c d [idEntry]
  history : ∃ source, Blank (stateAt source f.stage) (start c d ByteArray.empty).fields ∧
    Applied source s.mem f.stage [] [idEntry] (some 0)

theorem IdentitySite.advance {rc} (h : IdentitySite f s c d) (pos : After f .identity t)
    (run : Applied s.mem t.mem f.stage [] [idEntry] rc) :
    rc = some 0 ∧ PublicSite f (evalArgs publicArgs t) c d := by
  obtain ⟨success,table⟩ := run.identity h.blank
  obtain ⟨sitePC,kept,root,key,nk,value,nv⟩ := At.public_call pos
  refine ⟨success,⟨sitePC,root,key,nk,value,nv,?_,?_⟩⟩
  · rw [kept]; exact table
  · rw [kept]
    exact ⟨_,h.blank,success ▸ run⟩

structure EndpointSite (f : Frame) (s : CPU) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .endpoint)
  root : s.reg 10 = f.stage
  source : s.reg 11 = f.config + 80
  table : PartialTable s.mem f.stage c d [idEntry,publicEntry d]
  history : ∃ initial prior, Blank (stateAt initial f.stage) (start c d ByteArray.empty).fields ∧
    Applied initial prior f.stage [] [idEntry] (some 0) ∧
    Applied prior s.mem f.stage [idEntry] [publicEntry d] (some 0)

theorem PublicSite.advance {rc} (h : PublicSite f s c d) (pos : After f .publicEntry t)
    (ok : c.scalar = some d)
    (run : Applied s.mem t.mem f.stage [idEntry] [publicEntry d] rc) :
    rc = some 0 ∧ EndpointSite f (evalArgs endpointArgs t) c d := by
  obtain ⟨success,table⟩ := run.publicKey ok h.table
  obtain ⟨sitePC,kept,root,src⟩ := At.endpoint_call pos
  refine ⟨success,⟨sitePC,root,src,?_,?_⟩⟩
  · rw [kept]; exact table
  · rw [kept]
    obtain ⟨initial,blank,first⟩ := h.history
    exact ⟨initial,_,blank,first,success ▸ run⟩

structure BuildSite (f : Frame) (s : CPU) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .build)
  root : s.reg 10 = f.stage
  bytes : Same (stateAt s.mem f.stage) (Init.stage c d)
  input : StateInput s.mem f.stage (c.record d) c.key

theorem EndpointSite.advance {rc} (h : EndpointSite f s c d) (pos : After f .endpoint t)
    (ok : c.scalar = some d)
    (run : Applied s.mem t.mem f.stage [idEntry,publicEntry d] c.writes rc) :
    rc = some 0 ∧ BuildSite f (evalArgs buildArgs t) c d := by
  obtain ⟨_,_,blank,first,second⟩ := h.history
  obtain ⟨success,bytes,input⟩ := run.endpoint ok blank first second
  obtain ⟨sitePC,kept,root⟩ := At.build_call pos
  refine ⟨success,⟨sitePC,root,?_,?_⟩⟩
  · rw [kept]; exact bytes
  · rw [kept]; exact input

end Discv5.Init.RISCV64
