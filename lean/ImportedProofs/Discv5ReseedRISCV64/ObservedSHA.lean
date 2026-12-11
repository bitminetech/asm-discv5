import ImportedProofs.Discv5ReseedRISCV64.ObservationGrant

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

def publicSHAObserveCode (s : CPU) (code : List Instruction) : List Access :=
  (accessTrace code s).flatMap nativeObservation

/-- The observation at each retirement uses the projected CPU for effective
addresses and the pinned image decoder. Permission witnesses use the
pre-retirement native machine after exactly the scheduled exterior write. -/
inductive ObservedPeerSHAPath (layout : TranslatedMemory) (ordinary : Addr → Prop) (base : Addr) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) →
    List instruction → List Access → RegisterMachine → Prop where
  | nil (m) : ObservedPeerSHAPath layout ordinary base m [] [] [] m
  | cons {before next final peer peers ast tail remaining s i}
      (projection : VirtualState layout (applyPeer before peer) s)
      (image : ImageLoaded base s.mem)
      (decoded : decodeAt (s.pc - base).toNat = some i)
      (allowed : (i.observations s).all (Access.permitted s.mem) = true)
      (fetch : FetchAuthority layout (applyPeer before peer) s)
      (data : VirtualData layout (setNextPC (applyPeer before peer) (s.advance i.bytes).pc) s)
      (granted : ∀ a ∈ (i.observations s).flatMap nativeObservation,
        ObservationGranted layout (applyPeer before peer) s i.bytes a)
      (retired : stepScalar.run (applyPeer before peer) = .ok (some ast) next)
      (frame : RAMFrame layout.owned (applyPeer before peer) next)
      (effects : NativeEffects (applyPeer before peer) next)
      (rest : ObservedPeerSHAPath layout ordinary base next peers tail remaining final) :
      ObservedPeerSHAPath layout ordinary base before (peer :: peers) (ast :: tail)
        ((i.observations s).flatMap nativeObservation ++ remaining) final

theorem publicSHAObserveCode_cons (s : CPU) (i : Instruction) (tail : List Instruction) :
    publicSHAObserveCode s (i :: tail) =
      (i.observations s).flatMap nativeObservation ++ publicSHAObserveCode (i.step s) tail := by
  simp [publicSHAObserveCode, accessTrace]

theorem runObservedPeerSHA {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {base : Addr} {s out initial : CPU} {code : List Instruction} {entered m : RegisterMachine}
    (path : ImageExecution base s code out) (perms : PermittedPath base s code)
    (fits : base.toNat + Crypto.RISCV64.image.size ≤ 2^64) (aligned : base.toNat % 8 = 0)
    (executable : s.mem.canExec base (codeEnd + 2) = true)
    (boundary : (s.pc-base).toNat ∈ shaStarts)
    (profile : PeerPlatform layout ordinary entered initial)
    (ready : SystemRegistersAgree entered m) (permissionView : SamePermission initial s)
    (metadata : RAMFrame ordinary entered m) (view : VirtualState layout m s)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = code.length) :
    ∃ final asts, ObservedPeerSHAPath layout ordinary base m peers asts (publicSHAObserveCode s code) final ∧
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
        obtain ⟨ast,after,step,_,lastView,unchanged,framed,effects⟩ := virtualSHAstep agree
          (profile.native _ (ready.trans stable)) nextProfile fetch (data _) loaded decoded
          boundary fits aligned executable allowed
        have granted := grantSHAObservations decoded boundary fits aligned executable fetch (data _) allowed
        have changed := frame_widen framed profile.ownsOrdinary
        by_cases returns : i.op = .ret
        · have noTail := last returns
          subst tail
          cases rest
          have empty : peers = [] := List.length_eq_zero_iff.mp (by simpa using ticks)
          subst peers
          rw [publicSHAObserveCode_cons]
          exact ⟨after,[ast],.cons agree loaded decoded allowed fetch (data _) granted step framed effects (.nil _),
            rfl,lastView,stable.trans unchanged,kept.trans changed⟩
        · have nextBoundary := (sha_site boundary decoded).2 _ (step_offset returns)
          have tailTicks : peers.length = tail.length := by simpa using ticks
          obtain ⟨final,asts,ran,count,endView,endStable,endFrame⟩ := ih tailPerms
            ((permitted_step_exec i s _ _).trans executable) nextBoundary
            ((ready.trans stable).trans unchanged)
            (fun p => (permissionView p).trans (step_keeps_permissions i s p))
            ((metadata.trans kept).trans changed) lastView peers tailTicks
          rw [publicSHAObserveCode_cons]
          exact ⟨final,ast::asts,.cons agree loaded decoded allowed fetch (data _) granted step framed effects ran,
            by simp [count],endView,
            (stable.trans unchanged).trans endStable,(kept.trans changed).trans endFrame⟩


theorem observedSHA_call {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial s : CPU} {base : Addr}
    {message : Crypto.Reference.ByteList} {extent : Nat}
    (entry : CallerEntry base s message extent)
    (fetchTail : s.mem.canExec (base + BitVec.ofNat 64 codeEnd) 2 = true)
    (platform : PeerPlatform layout ordinary entered initial)
    (ready : SystemRegistersAgree entered m) (permissions : SamePermission initial s)
    (metadata : RAMFrame ordinary entered m) (view : VirtualState layout m s)
    (peers : List (Option (PeerWrite layout ordinary)))
    (ticks : peers.length = callSteps message.bytes.size) :
    ∃ final out asts, ObservedPeerSHAPath layout ordinary base m peers asts
      (publicSHAObserve s message.bytes.size) final ∧ asts.length = peers.length ∧
      VirtualState layout final out ∧ CallResult s out message ∧ FrameResult s out ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ SamePermission s out := by
  obtain ⟨out,path,perms,result,frame⟩ := sha_call_path entry
  have start : (s.pc-base).toNat ∈ shaStarts := by simpa [entry.pc] using sha_entry_boundary
  have executable : s.mem.canExec base (codeEnd + 2) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) base (codeEnd + 2)).mpr
    intro j within
    by_cases text : j < codeEnd
    · exact (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) base codeEnd).mp entry.textExecute j text
    · have rest := (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x)
        (base + BitVec.ofNat 64 codeEnd) 2).mp fetchTail (j-codeEnd) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega : codeEnd ≤ j)] at rest
      exact rest
  unfold callSteps at ticks
  rw [← call_instruction_count] at ticks
  obtain ⟨final,asts,ran,count,projection,system,stable⟩ :=
    runObservedPeerSHA path perms entry.imageValid entry.imageAligned executable start
      platform ready permissions metadata view peers ticks
  exact ⟨final,out,asts,ran,count.trans ticks.symm,projection,result,frame,system,stable,
    execution_keeps_permissions path⟩

end Discv5.Reseed.RISCV64
