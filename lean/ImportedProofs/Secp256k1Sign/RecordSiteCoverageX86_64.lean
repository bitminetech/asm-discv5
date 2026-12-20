import ImportedProofs.Secp256k1Sign.RecordRoundCoverageX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


open Crypto.Baseline (AccessEvent CallAccess)
variable {scope : BorrowScope} {s t u : Cpu} {l : LinkLayout} {base state work : Address}
    {x : Input} {sk : Vector UInt8 32}
open Crypto.Poly1305.X86_64 (move)

def siteTrace (sites : SiteTrace) :=
  sites.1 ++ sites.2.1 ++ sites.2.2.1 ++ sites.2.2.2

theorem Front.covered {link a i v e c}
    (h : Front l link scope a i x sk s t u v e c) :
    BlockCovered i.rip (statePtr i) (workPtr i) (siteTrace (frontSites l s t u v)) := by
  have h₁ := h.contentRun.header
  have h₂ := h.contentRun.body
  obtain ⟨_,hash,_⟩ := h.digestRun
  rw [frontSites,list_events _ _ _ h₁.live,body_events _ _ _ h₂.live,
    digest_events _ _ h₂.transfer.live,sign_events _ _ hash.live,h₁.start,h₂.start,h₁.top,h₂.top,
    h₂.pc,h₂.stack,hash.pc,hash.stack]
  simp (config := {decide := true}) [BlockCovered,DataCovered,covered_self,covered_add,extent,
      BitVec.add_assoc,siteTrace,listStart,bodyStart,site,Envelope.bodyEdge,move,branch]

theorem Produced.covered {a b g m sig v xs ys events}
    (h : Produced a b g l base state work x sk m sig s t u v xs ys events) :
    BlockCovered base state work (siteTrace (tailSites l s t u v)) := by
  rw [tailSites,list_events _ _ _ h.header.live,signature_events _ _ h.header.done.restored.2.2.1,
    body_events _ _ _ h.copy.live,record_events _ h.copy.transfer.live,h.header.pc,h.header.stack,
    h.header.start,h.header.top,h.copy.start,h.copy.top,h.pc]
  simp (config := {decide := true}) [BlockCovered,DataCovered,covered_self,covered_add,extent,
      BitVec.add_assoc,siteTrace,listStart,bodyStart,site,Envelope.edge,move,branch]

theorem SignRetired.covered {i m} (h : SignRetired base state i x sk m s) :
    BlockCovered base state work (parentTrace (statusOps s.regs.rax) s) := by
  rw [status_events h.live h.small h.jump,h.resume.back]
  split <;> simp (config := {decide := true}) [BlockCovered,covered_add,extent,
      BitVec.add_assoc,keyCompare,keySkip,keyAdjust,keyTest,keyExit]

def releaseTrace : Option StoreTrace → PartTrace
  | none => []
  | some (a,b) => a ++ b

theorem Produced.release_covered {a b g m sig v xs ys events out trace storage}
    (h : Produced a b g l base state work x sk m sig s t u v xs ys events)
    (target : canonical (base + 327) = true)
    (pub : StoreSeen g l base x sig v out trace storage) :
    BlockCovered base state work (releaseTrace storage) := by
  cases pub with
  | reject => simp [releaseTrace,BlockCovered]
  | release fit copy =>
    obtain ⟨ip,sp,ptr,live,ret⟩ := h.store_point target fit copy
    rw [storeSites,publish_events _ _ live,zero_events,ip,sp,ptr,ret]
    simp (config := {decide := true}) [BlockCovered,DataCovered,covered_self,covered_add,extent,
      BitVec.add_assoc,releaseTrace,branch,move,successOp]

def closingTrace : Option (SiteTrace × Option StoreTrace) → PartTrace
  | none => []
  | some (sites,store) => siteTrace sites ++ releaseTrace store

theorem Closing.covered {a b g m events obs}
    (h : Closing a b g l base state work x sk m s t events obs)
    (target : canonical (base + 327) = true) :
    BlockCovered base state work (closingTrace obs) := by
  cases h with
  | failed => simp [closingTrace,BlockCovered]
  | built _ run pub => exact run.covered.append (run.release_covered target pub)

end Discv5.RecordBuild.X86_64
