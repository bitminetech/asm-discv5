import ImportedProofs.Discv5ReseedRISCV64.ObservationGrant

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LoadBE.RISCV64 (Site)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

/-- An actual Sail retirement with its executable fetch granules and the data
operation of the decoded instruction. Peer writes are visible only outside
borrowed physical backing and the owned wrapper and child cells. -/
inductive ObservedPeerLocalPath (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (which : LinkedImage) (base : Addr) : RegisterMachine →
      List (Option (PeerWrite layout ordinary)) → List Site → List Access → RegisterMachine → Prop where
  | nil (m) : ObservedPeerLocalPath layout ordinary which base m [] [] [] m
  | cons {before next final peer peers site tail remaining s op}
      (projection : VirtualState layout (applyPeer before peer) s)
      (localAt : LocalAt which base s site op)
      (fetch : FetchAuthority layout (applyPeer before peer) s)
      (data : VirtualData layout
        (setNextPC (applyPeer before peer) (s.advance site.encoding.width).pc) s)
      (granted : ∀ a ∈ fetchGranules s.pc site.encoding.width ++ op.accesses s,
        ObservationGranted layout (applyPeer before peer) s site.encoding.width a)
      (retired : stepScalar.run (applyPeer before peer) = .ok (some site.instr) next)
      (frame : RAMFrame layout.owned (applyPeer before peer) next)
      (effects : NativeEffects (applyPeer before peer) next)
      (rest : ObservedPeerLocalPath layout ordinary which base next peers tail remaining final) :
      ObservedPeerLocalPath layout ordinary which base before (peer :: peers) (site :: tail)
        (fetchGranules s.pc site.encoding.width ++ op.accesses s ++ remaining) final

def observeLocal (s : CPU) : List Site → List Access
  | [] => []
  | site :: rest =>
    match projectedInstruction site with
    | none => []
    | some i => fetchGranules s.pc i.bytes ++ i.op.accesses s ++ observeLocal (i.step s) rest

theorem LocalPath.observe_peer {which : LinkedImage} {base : Addr} {s out initial : CPU}
    {code : List Discv5.LoadBE.RISCV64.Site} (path : LocalPath which base s code out)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (permissions : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = code.length) :
    ∃ final, ObservedPeerLocalPath layout ordinary which base m peers code (observeLocal s code) final ∧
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
      have stable := applyPeer_sys m peer
      have kept := applyPeer_frame m peer
      have projected := applyPeer_view view peer
      obtain ⟨fetch, data⟩ := platform.ram affected s (system.trans stable) permissions (metadata.trans kept) projected
      have word := fetchWord first.member first.image
      rw [← first.pc] at word
      obtain ⟨mid, ran, state, unchanged, frame,effects⟩ := retireLocal first.member first.scalar projected
        (platform.native affected (system.trans stable)) fetch first.aligned first.executable word first.valid
        (platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC affected _)))
        (data _) first.permissions
      have ordinaryWrites := frame_widen frame platform.ownsOrdinary
      have tailTicks : peers.length = tail.length := by simpa using ticks
      obtain ⟨final, witness, agreement, endSys, endFrame⟩ := ih state
        ((system.trans stable).trans unchanged) (fun p => (permissions p).trans (step_keeps_permissions _ _ p))
        ((metadata.trans kept).trans ordinaryWrites) peers tailTicks
      simp only [observeLocal, projectedInstruction, first.scalar]
      have granted : ∀ a ∈ fetchGranules s.pc site.encoding.width ++ op.accesses s,
          ObservationGranted layout affected s site.encoding.width a := by
        intro a member
        rcases List.mem_append.mp member with execute | memory
        · exact grantLocalFetches first.member first.image first.pc fetch first.executable first.aligned a execute
        · exact grantData first.valid (data _) first.permissions a memory
      exact ⟨final, .cons projected first fetch (data _) granted ran frame effects witness, agreement, (stable.trans unchanged).trans endSys,
        (kept.trans ordinaryWrites).trans endFrame⟩

end Discv5.Reseed.RISCV64
