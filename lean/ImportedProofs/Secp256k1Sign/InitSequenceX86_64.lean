import ImportedProofs.Secp256k1Sign.InitSeedArgsX86_64
import ImportedProofs.Secp256k1Sign.InitSetterAfterX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt StateInput)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 40000
set_option maxHeartbeats 3300000
attribute [local irreducible] nodeId

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn}

structure IdentitySite (f : Frame) (s : Cpu) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .identity)
  root : s.regs.get .rdi = f.stage
  key : s.regs.get .rsi = f.pool
  nk : s.regs.get .rdx = 2
  value : s.regs.get .rcx = f.pool + 2
  nv : s.regs.get .r8 = 2
  blank : Blank (stateAt (byteView s.mem) f.stage) (start c d ByteArray.empty).fields

theorem SeedSite.identity {base target branch auth tr}
    (h : SeedSite f s c d) (space : Space f)
    (r : Reseeding.Return base target branch (invoke l f .reseed s) t auth c tr)
    (config : Slice (byteView t.mem) f.config 152 c.byte) :
    IdentitySite f (execute identityArgs (execute timers t)) c d := by
  obtain ⟨pos,digest⟩ := r.resume h.sitePC h.dst
  have frame := h.stable space r
  obtain ⟨done,mem⟩ := At.clock pos config
  obtain ⟨sitePC,kept,root,key,nk,value,nv⟩ := done.identity_call
  refine ⟨sitePC,root,key,nk,value,nv,?_⟩
  rw [kept,mem]
  exact timers_ready h.data digest frame

structure PublicSite (f : Frame) (s : Cpu) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .publicEntry)
  root : s.regs.get .rdi = f.stage
  key : s.regs.get .rsi = f.pool + 24
  nk : s.regs.get .rdx = 9
  value : s.regs.get .rcx = f.stage + 32
  nv : s.regs.get .r8 = 33
  table : PartialTable (byteView s.mem) f.stage c d [idEntry]
  history : ∃ source, Blank (stateAt source f.stage) (start c d ByteArray.empty).fields ∧
    Applied source (byteView s.mem) f.stage [] [idEntry] (some 0)

theorem IdentitySite.advance {rc} (h : IdentitySite f s c d) (pos : After f .identity t)
    (run : Applied (byteView s.mem) (byteView t.mem) f.stage [] [idEntry] rc) :
    rc = some 0 ∧ PublicSite f (execute publicArgs t) c d := by
  obtain ⟨success,table⟩ := run.identity h.blank
  obtain ⟨sitePC,kept,root,key,nk,value,nv⟩ := At.public_call pos
  refine ⟨success,⟨sitePC,root,key,nk,value,nv,?_,?_⟩⟩
  · rw [kept]; exact table
  · rw [kept]
    exact ⟨_,h.blank,success ▸ run⟩

structure EndpointSite (f : Frame) (s : Cpu) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .endpoint)
  root : s.regs.get .rdi = f.stage
  source : s.regs.get .rsi = f.config + 80
  table : PartialTable (byteView s.mem) f.stage c d [idEntry,publicEntry d]
  history : ∃ initial prior, Blank (stateAt initial f.stage) (start c d ByteArray.empty).fields ∧
    Applied initial prior f.stage [] [idEntry] (some 0) ∧
    Applied prior (byteView s.mem) f.stage [idEntry] [publicEntry d] (some 0)

theorem PublicSite.advance {rc} (h : PublicSite f s c d) (pos : After f .publicEntry t)
    (ok : c.scalar = some d)
    (run : Applied (byteView s.mem) (byteView t.mem) f.stage [idEntry] [publicEntry d] rc) :
    rc = some 0 ∧ EndpointSite f (execute endpointArgs t) c d := by
  obtain ⟨success,table⟩ := run.publicKey ok h.table
  obtain ⟨sitePC,kept,root,src⟩ := At.endpoint_call pos
  refine ⟨success,⟨sitePC,root,src,?_,?_⟩⟩
  · rw [kept]; exact table
  · rw [kept]
    obtain ⟨initial,blank,first⟩ := h.history
    exact ⟨initial,_,blank,first,success ▸ run⟩

structure BuildSite (f : Frame) (s : Cpu) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .build)
  root : s.regs.get .rdi = f.stage
  bytes : Same (stateAt (byteView s.mem) f.stage) (Init.stage c d)
  input : StateInput (byteView s.mem) f.stage (c.record d) c.key

theorem EndpointSite.advance {rc} (h : EndpointSite f s c d) (pos : After f .endpoint t)
    (ok : c.scalar = some d)
    (run : Applied (byteView s.mem) (byteView t.mem) f.stage [idEntry,publicEntry d] c.writes rc) :
    rc = some 0 ∧ BuildSite f (execute buildArgs t) c d := by
  obtain ⟨_,_,blank,first,second⟩ := h.history
  obtain ⟨success,bytes,input⟩ := run.endpoint ok blank first second
  obtain ⟨sitePC,kept,root⟩ := At.build_call pos
  refine ⟨success,⟨sitePC,root,?_,?_⟩⟩
  · rw [kept]; exact bytes
  · rw [kept]; exact input

end Discv5.Init.X86_64
