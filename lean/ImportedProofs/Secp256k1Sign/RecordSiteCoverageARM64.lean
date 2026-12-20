import ImportedProofs.Secp256k1Sign.RecordRoundCoverageARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


open Crypto.Baseline (AccessEvent CallAccess)
variable {scope : BorrowScope} {s t u : State} {l : LinkLayout} {base state work : Address}
    {x : Input} {sk : Vector UInt8 32}

def siteTrace (sites : SiteTrace) :=
  sites.1 ++ sites.2.1 ++ sites.2.2.1 ++ sites.2.2.2

theorem Front.covered {link a fpcr i v e c}
    (h : Front l link scope a fpcr i x sk s t u v e c) :
    BlockCovered i.pc (statePtr i) (workPtr i) (siteTrace (frontSites l s t u v)) := by
  have h₁ := h.contentRun.header
  have h₂ := h.contentRun.body
  have pc : u.pc = i.pc + 0x90 := by rw [h₂.pc,h₂.start,BitVec.add_assoc];rfl
  rw [frontSites,list_events l h₁.start,body_events l h₂.start,digest_events l pc,
    sign_events l h.digestRun.pc,h₁.start,h₂.start,pc,h.digestRun.pc]
  simp (config := {decide := true}) [BlockCovered,covered_add,extent,
      BitVec.add_assoc,observation,siteTrace,listStart,bodyStart]

theorem Produced.covered {m sig v xs ys events}
    (h : Produced l base state work x sk m sig s t u v xs ys events) :
    BlockCovered base state work (siteTrace (tailSites l s t u v)) := by
  have pc : t.pc = base + 0xdc := by rw [h.header.pc,h.header.start,BitVec.add_assoc];rfl
  rw [tailSites,list_events l h.header.start,signature_events l pc,body_events l h.copy.start,record_events,
    h.header.start,h.copy.start,h.pc,pc]
  simp (config := {decide := true}) [BlockCovered,covered_add,extent,
      BitVec.add_assoc,observation,siteTrace,listStart,bodyStart]

theorem SignRetired.covered {i m} (h : SignRetired base state i x sk m s) :
    BlockCovered base state work (decodedEvents (statusOps (s.readReg64 .x0)) s) := by
  rw [status_events h.resume.back,h.resume.back]
  split <;> simp (config := {decide := true}) [BlockCovered,covered_add,extent,
      BitVec.add_assoc,observation]

def releaseTrace : Option StoreTrace → PartTrace
  | none => []
  | some (a,b) => a ++ b

theorem Produced.release_covered {m sig v xs ys events out trace storage}
    (h : Produced l base state work x sk m sig s t u v xs ys events)
    (write : v.mem.canWrite (state + 184) 8 = true)
    (pub : StoreSeen l x sig v out trace storage) :
    BlockCovered base state work (releaseTrace storage) := by
  cases pub with
  | reject => simp [releaseTrace,BlockCovered]
  | release fit copy =>
    obtain ⟨ip,_,ptr,access,ret,_⟩ := h.store_point write fit copy
    rw [storeSites,publish_events l ip access,zero_events,ip,ptr,ret]
    simp (config := {decide := true}) [BlockCovered,DataCovered,covered_add,extent,
      BitVec.add_assoc,observation,releaseTrace]

def closingTrace : Option (SiteTrace × Option StoreTrace) → PartTrace
  | none => []
  | some (sites,store) => siteTrace sites ++ releaseTrace store

theorem Closing.covered {m events obs}
    (h : Closing l base state work x sk m s t events obs) :
    BlockCovered base state work (closingTrace obs) := by
  cases h with
  | failed => simp [closingTrace,BlockCovered]
  | built _ run write pub => exact run.covered.append (run.release_covered write pub)

end Discv5.RecordBuild.ARM64
