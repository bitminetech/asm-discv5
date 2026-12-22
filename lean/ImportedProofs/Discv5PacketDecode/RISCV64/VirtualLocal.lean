import ImportedProofs.Discv5PacketDecode.RISCV64.DecodeScalar
import ImportedProofs.Discv5PacketDecode.RISCV64.VirtualWord
import ImportedProofs.Discv5HashRISCV64.VirtualWord
import ImportedProofs.Discv5ReseedRISCV64.ObservedLocal

namespace Discv5.PacketDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState UserDecodeProfile FetchAuthority VirtualData
  WrapperFetchPermission SamePermission PeerWrite PeerPlatform applyPeer NativeEffects fetchGranules
  ObservationGranted grantFetches grantData)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LogDistance.RISCV64 (Site Encoding)

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

structure VirtualLocalAt (linked : LinkedImage) (base : Addr) (s : CPU) (site : Site) (op : Op) : Prop where
  member : site ∈ sites linked
  atPC : s.pc = base + BitVec.ofNat 64 site.offset
  projection : scalarOp site.instr = some op
  even : s.pc.toNat % 2 = 0
  executable : WrapperFetchPermission s
  bits : instructionBits s.mem s.pc = site.encoding.fetchResult
  valid : validOperands op = true
  data : ∀ a ∈ op.accesses s, a.permitted s.mem = true

theorem virtual_local {linked : LinkedImage} {base : Addr} {site : Site} {op : Op}
    {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (atSite : VirtualLocalAt linked base s site op)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (fetch : FetchAuthority layout m s)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance site.encoding.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance site.encoding.width).pc) s) :
    ∃ out, stepScalar.run m = .ok (some site.instr) out ∧
      VirtualState layout out ((⟨op, site.encoding.width⟩ : Instruction).step s) ∧
      SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  have loaded := Discv5.Reseed.RISCV64.fetchWrapper view profile fetch atSite.even atSite.executable
  have compressed := run_currentlyEnabled_zca m profile.misa
  have parsed : decodeFetched m (instructionBits s.mem s.pc) =
      some (site.encoding.width, .ok site.instr m) := by
    rw [atSite.bits]
    have fromImage := decoded m compressed profile.landing atSite.member
    cases shape : site.encoding <;>
      simpa [shape, Encoding.width, Encoding.decode, Encoding.fetchResult, decodeFetched] using fromImage
  obtain ⟨next,retired,mapped,stable,framed,effects⟩ :=
    Discv5.Reseed.RISCV64.projectedVirtual view atSite.projection atSite.valid atSite.even
      nextProfile data atSite.data
  exact ⟨next,stepScalar_of_fetch loaded parsed compressed retired,mapped,stable,framed,effects⟩

inductive LogicalLocalPath (linked : LinkedImage) (base : Addr) : CPU → List Site → CPU → Prop where
  | nil (s) : LogicalLocalPath linked base s [] s
  | cons {s out site tail op}
      (atSite : VirtualLocalAt linked base s site op)
      (rest : LogicalLocalPath linked base ((⟨op, site.encoding.width⟩ : Instruction).step s) tail out) :
    LogicalLocalPath linked base s (site :: tail) out

theorem LogicalLocalPath.append {linked : LinkedImage} {base : Addr} {s mid out : CPU}
    {front tail : List Site} (before : LogicalLocalPath linked base s front mid)
    (after : LogicalLocalPath linked base mid tail out) :
    LogicalLocalPath linked base s (front ++ tail) out := by
  induction before with
  | nil => exact after
  | cons atSite _ later => exact .cons atSite (later after)

theorem LogicalLocalPath.permissions {linked : LinkedImage} {base : Addr} {s out : CPU}
    {code : List Site} (path : LogicalLocalPath linked base s code out) : SamePermission s out := by
  induction path with
  | nil => intro; rfl
  | @cons s _ site _ op _ _ later =>
    intro address
    exact (Discv5.Reseed.RISCV64.step_keeps_permissions
      (⟨op, site.encoding.width⟩ : Instruction) s address).trans (later address)

inductive ScheduledLocal (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (linked : LinkedImage) (base : Addr) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) → List Site → List Access → RegisterMachine → Prop where
  | nil (s) : ScheduledLocal layout ordinary linked base s [] [] [] s
  | cons {before next final peer peers site tail remaining s op}
      (projection : VirtualState layout (applyPeer before peer) s)
      (atSite : VirtualLocalAt linked base s site op)
      (fetch : FetchAuthority layout (applyPeer before peer) s)
      (permissions : VirtualData layout
        (setNextPC (applyPeer before peer) (s.advance site.encoding.width).pc) s)
      (granted : ∀ a ∈ fetchGranules s.pc site.encoding.width ++ op.accesses s,
        ObservationGranted layout (applyPeer before peer) s site.encoding.width a)
      (retired : stepScalar.run (applyPeer before peer) = .ok (some site.instr) next)
      (ownWrites : RAMFrame layout.owned (applyPeer before peer) next)
      (effects : NativeEffects (applyPeer before peer) next)
      (rest : ScheduledLocal layout ordinary linked base next peers tail remaining final) :
    ScheduledLocal layout ordinary linked base before (peer :: peers) (site :: tail)
      (fetchGranules s.pc site.encoding.width ++ op.accesses s ++ remaining) final

def wrapperObservations (s : CPU) : List Site → List Access
  | [] => []
  | site :: rest =>
    match scalarOp site.instr with
    | none => []
    | some op => fetchGranules s.pc site.encoding.width ++ op.accesses s ++
      wrapperObservations ((⟨op, site.encoding.width⟩ : Instruction).step s) rest

theorem LogicalLocalPath.scheduled {linked : LinkedImage} {base : Addr} {s out initial : CPU}
    {sites : List Site} (path : LogicalLocalPath linked base s sites out)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (permissions : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = sites.length) :
    ∃ final, ScheduledLocal layout ordinary linked base m peers sites (wrapperObservations s sites) final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final := by
  induction path generalizing m peers with
  | nil =>
    cases peers with
    | nil => exact ⟨m,.nil _,view,fun _ _ => rfl,RAMFrame.refl _ _⟩
    | cons => simp at ticks
  | @cons s out site tail op first rest ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer peers =>
      let affected := applyPeer m peer
      have stable := Discv5.Reseed.RISCV64.applyPeer_sys m peer
      have kept := Discv5.Reseed.RISCV64.applyPeer_frame m peer
      have projected := Discv5.Reseed.RISCV64.applyPeer_view view peer
      obtain ⟨fetch,data⟩ := platform.ram affected s (system.trans stable) permissions (metadata.trans kept) projected
      obtain ⟨mid,ran,state,unchanged,frame,effects⟩ := virtual_local first projected
        (platform.native affected (system.trans stable)) fetch
        (platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC affected _))) (data _)
      have ordinaryWrites := Discv5.Reseed.RISCV64.frame_widen frame platform.ownsOrdinary
      have tailTicks : peers.length = tail.length := by simpa using ticks
      obtain ⟨final,witness,agreement,endSys,endFrame⟩ := ih state
        ((system.trans stable).trans unchanged) (fun p => (permissions p).trans (Discv5.Reseed.RISCV64.step_keeps_permissions _ _ p))
        ((metadata.trans kept).trans ordinaryWrites) peers tailTicks
      simp only [wrapperObservations,first.projection]
      have granted : ∀ a ∈ fetchGranules s.pc site.encoding.width ++ op.accesses s,
          ObservationGranted layout affected s site.encoding.width a := by
        intro a member
        rcases List.mem_append.mp member with fetched | accessed
        · apply grantFetches fetch first.executable first.even ?_ a fetched
          intro long
          have word := first.bits
          cases encoding : site.encoding with
          | compressed low => simp [encoding, Encoding.width] at long
          | base full =>
            rw [encoding] at word
            cases tag : isRVC (s.mem.read16 s.pc)
            · rfl
            · rw [instructionBits, tag, if_pos rfl] at word
              cases word
        · exact grantData first.valid (data _) first.data a accessed
      exact ⟨final,.cons projected first fetch (data _) granted ran frame effects witness,
        agreement,(stable.trans unchanged).trans endSys,(kept.trans ordinaryWrites).trans endFrame⟩

end Discv5.PacketDecode.RISCV64
