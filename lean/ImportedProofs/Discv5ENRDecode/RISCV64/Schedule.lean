import ImportedProofs.Discv5ENRDecode.RISCV64.OperandSize
import ImportedProofs.Discv5ReseedRISCV64.Peer

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

/-- Linux supplies ordinary halfword mappings in addition to the virtual
    permissions and stable translation metadata required by the scalar core. -/
structure DecoderPlatform (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (entered : RegisterMachine) (initial : CPU) extends PeerPlatform layout ordinary entered initial where
  half : ∀ m s, SystemRegistersAgree entered m → SamePermission initial s →
    RAMFrame ordinary entered m → VirtualState layout m s →
    ∀ bytes : Nat, HalfData layout (setNextPC m (s.advance bytes).pc) s

inductive LogicalLocalPath (linked : LinkedImage) (base : Addr) : CPU → List Site → CPU → Prop where
  | nil (s) : LogicalLocalPath linked base s [] s
  | cons {s out site tail op}
      (atSite : VirtualLocalAt linked base s site op)
      (rest : LogicalLocalPath linked base (op.step s) tail out) :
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
    exact (op.permissions s address).trans (later address)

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
      (half : HalfData layout (setNextPC (applyPeer before peer) (s.advance site.encoding.width).pc) s)
      (granted : ∀ a ∈ fetchGranules s.pc site.encoding.width ++ op.operands s,
        ObservationGranted layout (applyPeer before peer) s site.encoding.width a)
      (retired : stepScalar.run (applyPeer before peer) = .ok (some site.instr) next)
      (ownWrites : RAMFrame layout.owned (applyPeer before peer) next)
      (effects : NativeEffects (applyPeer before peer) next)
      (rest : ScheduledLocal layout ordinary linked base next peers tail remaining final) :
    ScheduledLocal layout ordinary linked base before (peer :: peers) (site :: tail)
      (fetchGranules s.pc site.encoding.width ++ op.operands s ++ remaining) final

def wrapperObservations (s : CPU) : List Site → List Access
  | [] => []
  | site :: rest =>
    match localOp site.encoding.width site.instr with
    | none => []
    | some op => fetchGranules s.pc site.encoding.width ++ op.operands s ++
      wrapperObservations (op.step s) rest

theorem LogicalLocalPath.scheduled {linked : LinkedImage} {base : Addr} {s out initial : CPU}
    {sites : List Site} (path : LogicalLocalPath linked base s sites out)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (platform : DecoderPlatform layout ordinary entered initial)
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
      have h := platform.half affected s (system.trans stable) permissions (metadata.trans kept) projected
      obtain ⟨mid,ran,state,unchanged,frame,effects⟩ := virtual_local first projected
        (platform.native affected (system.trans stable)) fetch
        (platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC affected _))) (h _) (data _)
      have ordinaryWrites := Discv5.Reseed.RISCV64.frame_widen frame platform.ownsOrdinary
      have tailTicks : peers.length = tail.length := by simpa using ticks
      obtain ⟨final,witness,agreement,endSys,endFrame⟩ := ih state
        ((system.trans stable).trans unchanged) (fun p => (permissions p).trans (op.permissions s p))
        ((metadata.trans kept).trans ordinaryWrites) peers tailTicks
      simp only [wrapperObservations,first.projection]
      have granted : ∀ a ∈ fetchGranules s.pc site.encoding.width ++ op.operands s,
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
        · exact LocalOp.grant first.valid first.fits (data _) first.data a accessed
      exact ⟨final,.cons projected first fetch (data _) (h _) granted ran frame effects witness,
        agreement,(stable.trans unchanged).trans endSys,(kept.trans ordinaryWrites).trans endFrame⟩

end Discv5.ENRDecode.RISCV64
