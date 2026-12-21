import ImportedProofs.Secp256k1Sign.InitSeedArgsARM64
import ImportedProofs.Secp256k1Sign.InitSetterAfterARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt StateInput)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 40000
set_option maxHeartbeats 3300000
attribute [local irreducible] nodeId

variable {s t : State} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}

structure IdentitySite (f : Frame) (s : State) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .identity)
  root : s.readReg64 .x0 = f.stage
  key : s.readReg64 .x1 = f.pool
  nk : s.readReg64 .x2 = 2
  value : s.readReg64 .x3 = f.pool + 2
  nv : s.readReg64 .x4 = 2
  blank : Blank (stateAt s.mem f.stage) (start c d ByteArray.empty).fields

theorem SeedSite.identity {base target branch tr}
    (h : SeedSite f s c d) (space : Space f)
    (r : Reseeding.Return base target branch (invoke l f .reseed s) t c tr)
    (config : Slice t.mem f.config 152 c.byte) (access : Access t.mem f.config f.stage) :
    IdentitySite f (runDecoded identityArgs (runDecoded timers t)) c d := by
  obtain ⟨pos,digest⟩ := r.resume h.sitePC h.dst
  have frame := h.stable space r
  obtain ⟨done,mem⟩ := At.clock pos config access
  obtain ⟨sitePC,kept,root,key,nk,value,nv⟩ := done.identity_call
  refine ⟨sitePC,root,key,nk,value,nv,?_⟩
  rw [kept,mem]
  exact timers_ready h.data digest frame

structure PublicSite (f : Frame) (s : State) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .publicEntry)
  root : s.readReg64 .x0 = f.stage
  key : s.readReg64 .x1 = f.pool + 24
  nk : s.readReg64 .x2 = 9
  value : s.readReg64 .x3 = f.stage + 32
  nv : s.readReg64 .x4 = 33
  table : PartialTable s.mem f.stage c d [idEntry]
  history : ∃ source, Blank (stateAt source f.stage) (start c d ByteArray.empty).fields ∧
    Applied source s.mem f.stage [] [idEntry] (some 0)

theorem IdentitySite.advance {rc} (h : IdentitySite f s c d) (pos : After f .identity t)
    (run : Applied s.mem t.mem f.stage [] [idEntry] rc) :
    rc = some 0 ∧ PublicSite f (runDecoded publicArgs t) c d := by
  obtain ⟨success,table⟩ := run.identity h.blank
  obtain ⟨sitePC,kept,root,key,nk,value,nv⟩ := At.public_call pos
  refine ⟨success,⟨sitePC,root,key,nk,value,nv,?_,?_⟩⟩
  · rw [kept]; exact table
  · rw [kept]
    exact ⟨_,h.blank,success ▸ run⟩

structure EndpointSite (f : Frame) (s : State) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .endpoint)
  root : s.readReg64 .x0 = f.stage
  source : s.readReg64 .x1 = f.config + 80
  table : PartialTable s.mem f.stage c d [idEntry,publicEntry d]
  history : ∃ initial prior, Blank (stateAt initial f.stage) (start c d ByteArray.empty).fields ∧
    Applied initial prior f.stage [] [idEntry] (some 0) ∧
    Applied prior s.mem f.stage [idEntry] [publicEntry d] (some 0)

theorem PublicSite.advance {rc} (h : PublicSite f s c d) (pos : After f .publicEntry t)
    (ok : c.scalar = some d)
    (run : Applied s.mem t.mem f.stage [idEntry] [publicEntry d] rc) :
    rc = some 0 ∧ EndpointSite f (runDecoded endpointArgs t) c d := by
  obtain ⟨success,table⟩ := run.publicKey ok h.table
  obtain ⟨sitePC,kept,root,src⟩ := At.endpoint_call pos
  refine ⟨success,⟨sitePC,root,src,?_,?_⟩⟩
  · rw [kept]; exact table
  · rw [kept]
    obtain ⟨initial,blank,first⟩ := h.history
    exact ⟨initial,_,blank,first,success ▸ run⟩

structure BuildSite (f : Frame) (s : State) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .build)
  root : s.readReg64 .x0 = f.stage
  bytes : Same (stateAt s.mem f.stage) (Init.stage c d)
  input : StateInput s.mem f.stage (c.record d) c.key

theorem EndpointSite.advance {rc} (h : EndpointSite f s c d) (pos : After f .endpoint t)
    (ok : c.scalar = some d)
    (run : Applied s.mem t.mem f.stage [idEntry,publicEntry d] c.writes rc) :
    rc = some 0 ∧ BuildSite f (runDecoded buildArgs t) c d := by
  obtain ⟨_,_,blank,first,second⟩ := h.history
  obtain ⟨success,bytes,input⟩ := run.endpoint ok blank first second
  obtain ⟨sitePC,kept,root⟩ := At.build_call pos
  refine ⟨success,⟨sitePC,root,?_,?_⟩⟩
  · rw [kept]; exact bytes
  · rw [kept]; exact input

end Discv5.Init.ARM64
