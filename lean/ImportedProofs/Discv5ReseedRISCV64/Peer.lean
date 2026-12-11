import ImportedProofs.Discv5ReseedRISCV64.Resume

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

set_option maxRecDepth 20000
set_option maxHeartbeats 6800000

theorem frame_widen {small big : Addr → Prop} {m out : RegisterMachine}
    (h : RAMFrame small m out) (covers : ∀ p, small p → big p) :
    RAMFrame big m out :=
  fun p unchanged => h p (fun h => unchanged (covers p h))

/-- The platform's metadata lies outside ordinary RAM. All owned physical
writes are ordinary. Each immutable mapping grant may be reused when the
platform registers and physical metadata remain unchanged. -/
structure PeerPlatform (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (entered : RegisterMachine) (initial : CPU) : Prop where
  native : ∀ m, SystemRegistersAgree entered m → UserDecodeProfile m
  ownsOrdinary : ∀ a, layout.owned a → ordinary a
  ram : ∀ m s, SystemRegistersAgree entered m → SamePermission initial s →
    RAMFrame ordinary entered m → VirtualState layout m s →
    FetchAuthority layout m s ∧
      ∀ bytes : Nat, VirtualData layout (setNextPC m (s.advance bytes).pc) s

theorem PeerPlatform.serial {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered : RegisterMachine} {initial : CPU}
    (platform : PeerPlatform layout ordinary entered initial) : VirtualSHAPlatform layout entered initial :=
  ⟨platform.native, fun m s sys rights frame view =>
    platform.ram m s sys rights (frame_widen frame platform.ownsOrdinary) view⟩

/-- A peer may write any ordinary physical byte disjoint from the complete
buffer and instruction view. The patch preserves the exact indexed Sail maps
elsewhere, including metadata and all CPU state. -/
structure PeerWrite (layout : TranslatedMemory) (ordinary : Addr → Prop) where
  physical : Addr
  byte : BitVec 8
  writable : ordinary physical
  apart : ∀ a, layout.observed a → layout.backing a ≠ physical
  outsideOwned : ¬layout.owned physical

def applyPeer (m : RegisterMachine) {layout : TranslatedMemory} {ordinary : Addr → Prop} :
    Option (PeerWrite layout ordinary) → RegisterMachine
  | none => m
  | some step => patchRAM m step.physical step.byte

theorem applyPeer_sys (m : RegisterMachine) {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (peer : Option (PeerWrite layout ordinary)) :
    SystemRegistersAgree m (applyPeer m peer) := by
  cases peer <;> exact fun _ _ => rfl

theorem applyPeer_frame (m : RegisterMachine) {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (peer : Option (PeerWrite layout ordinary)) :
    RAMFrame ordinary m (applyPeer m peer) := by
  cases peer with
  | none => exact RAMFrame.refl _ _
  | some peer =>
    exact RAMFrame.insert peer.writable peer.byte

theorem applyPeer_view {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m : RegisterMachine} {s : CPU} (known : VirtualState layout m s)
    (peer : Option (PeerWrite layout ordinary)) : VirtualState layout (applyPeer m peer) s := by
  cases peer with
  | none => exact known
  | some patch =>
    refine ⟨known.regs.of_regs_eq rfl, ?_⟩
    intro a seen
    have notAt : (layout.backing a).toNat ≠ patch.physical.toNat :=
      fun bad => patch.apart a seen (BitVec.eq_of_toNat_eq bad)
    change (m.mem.insert patch.physical.toNat patch.byte)[(layout.backing a).toNat]?.getD 0 = _
    rw [Std.ExtHashMap.getElem?_insert]
    simpa only [beq_iff_eq, if_neg (Ne.symm notAt)] using known.ram a seen

/-- The environment may execute one ordinary exterior update before each
retirement. It cannot write a borrowed cell. -/
inductive PeerLocalPath (layout : TranslatedMemory) (ordinary : Addr → Prop) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) →
    List instruction → RegisterMachine → Prop
  | nil (m) : PeerLocalPath layout ordinary m [] [] m
  | cons {before next final peer peers ast tail}
      (retired : stepScalar.run (applyPeer before peer) = .ok (some ast) next)
      (frame : RAMFrame layout.owned (applyPeer before peer) next)
      (remaining : PeerLocalPath layout ordinary next peers tail final) :
      PeerLocalPath layout ordinary before (peer :: peers) (ast :: tail) final

theorem LocalPath.peer_native {which : LinkedImage} {base : Addr} {s out initial : CPU}
    {code : List Discv5.LoadBE.RISCV64.Site} (path : LocalPath which base s code out)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m entered : RegisterMachine}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (permissions : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = code.length) :
    ∃ final, PeerLocalPath layout ordinary m peers (code.map (·.instr)) final ∧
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
      obtain ⟨mid, ran, state, unchanged, frame,_⟩ := retireLocal first.member first.scalar projected
        (platform.native affected (system.trans stable)) fetch first.aligned first.executable word first.valid
        (platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC affected _)))
        (data _) first.permissions
      have ordinaryWrites := frame_widen frame platform.ownsOrdinary
      have tailTicks : peers.length = tail.length := by simpa using ticks
      obtain ⟨final, witness, agreement, endSys, endFrame⟩ := ih state
        ((system.trans stable).trans unchanged) (fun p => (permissions p).trans (step_keeps_permissions _ _ p))
        ((metadata.trans kept).trans ordinaryWrites) peers tailTicks
      exact ⟨final, .cons ran frame witness, agreement, (stable.trans unchanged).trans endSys,
        (kept.trans ordinaryWrites).trans endFrame⟩

theorem runPeerImage {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {base : Addr} {s out initial : CPU} {code : List Instruction} {entered m : RegisterMachine}
    (path : ImageExecution base s code out) (perms : PermittedPath base s code)
    (fits : base.toNat + Crypto.RISCV64.image.size ≤ 2^64) (aligned : base.toNat % 8 = 0)
    (executable : s.mem.canExec base (codeEnd + 2) = true)
    (boundary : (s.pc-base).toNat ∈ shaStarts)
    (profile : PeerPlatform layout ordinary entered initial)
    (ready : SystemRegistersAgree entered m) (permissionView : SamePermission initial s)
    (metadata : RAMFrame ordinary entered m) (view : VirtualState layout m s)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = code.length) :
    ∃ final asts, PeerLocalPath layout ordinary m peers asts final ∧
      asts.length = code.length ∧ VirtualState layout final out ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final := by
  induction path generalizing m peers with
  | nil =>
    cases peers with
    | nil => exact ⟨m,[],.nil _,rfl,view,fun _ _ => rfl,RAMFrame.refl _ _⟩
    | cons => simp at ticks
  | @cons s out i tail decoded last rest ih =>
    cases perms with
    | cons loaded allowed tailPerms =>
      cases peers with
      | nil => simp at ticks
      | cons peer peers =>
        let affected := applyPeer m peer
        have stable := applyPeer_sys m peer
        have kept := applyPeer_frame m peer
        have agree := applyPeer_view view peer
        obtain ⟨fetch, data⟩ := profile.ram affected s (ready.trans stable) permissionView (metadata.trans kept) agree
        have nextProfile := profile.native _ ((ready.trans stable).trans
          (SystemRegistersAgree.setNextPC affected (s.advance i.bytes).pc))
        obtain ⟨ast,after,step,_,lastView,unchanged,framed,_⟩ := virtualSHAstep agree
          (profile.native _ (ready.trans stable)) nextProfile fetch (data _) loaded decoded
          boundary fits aligned executable allowed
        have changed := frame_widen framed profile.ownsOrdinary
        by_cases returns : i.op = .ret
        · have noTail := last returns
          subst tail
          cases rest
          have empty : peers = [] := List.length_eq_zero_iff.mp (by simpa using ticks)
          subst peers
          exact ⟨after,[ast],.cons step framed (.nil _),rfl,lastView,stable.trans unchanged,kept.trans changed⟩
        · have nextBoundary := (sha_site boundary decoded).2 _ (step_offset returns)
          have tailTicks : peers.length = tail.length := by simpa using ticks
          obtain ⟨final,asts,ran,count,endView,endStable,endFrame⟩ := ih tailPerms
            ((permitted_step_exec i s _ _).trans executable) nextBoundary
            ((ready.trans stable).trans unchanged)
            (fun p => (permissionView p).trans (step_keeps_permissions i s p))
            ((metadata.trans kept).trans changed) lastView peers tailTicks
          exact ⟨final,ast::asts,.cons step framed ran,by simp [count],endView,
            (stable.trans unchanged).trans endStable,(kept.trans changed).trans endFrame⟩


end Discv5.Reseed.RISCV64
