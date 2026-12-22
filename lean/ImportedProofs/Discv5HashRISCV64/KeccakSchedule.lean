import ImportedProofs.Discv5HashRISCV64.KeccakVirtualFetch
import ImportedProofs.Discv5ReseedRISCV64.UserSHACall
import ImportedProofs.Discv5ReseedRISCV64.Peer
import ImportedProofs.Discv5ReseedRISCV64.ObservationGrant

namespace Discv5.Hash.RISCV64

open LeanRV64D
open Crypto Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes byteLength)
open Crypto.Keccak256.RISCV64 (instructions decodeChunk loaded allowed ImageReadOnly ScheduledExecution)
open Crypto.ARM64.Imported (allPerm_true_iff address_reconstruct)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

private theorem keccak_observations {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    {op : Keccak256.RISCV64.Op}
    (valid : validVirtualOp op = true) (even : s.pc.toNat % 2 = 0)
    (fetch : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (exec : s.mem.canExec s.pc 4 = true)
    (allowed : (op.observations s).all (Access.permitted s.mem) = true) :
    ∀ a ∈ (op.observations s).flatMap nativeObservation, ObservationGranted layout m s op.width a := by
  have onlyFetch (width : Nat) :
      ∀ a ∈ [Access.fetch s.pc width].flatMap nativeObservation, ObservationGranted layout m s width a := by
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, nativeObservation] using
      grantFullFetches (width := width) fetch exec even
  cases op with
  | xorImmediate => exact onlyFetch _
  | core i =>
    cases i with
    | scalar ins =>
      intro a seen
      change a ∈ (Access.fetch s.pc ins.bytes :: ins.op.accesses s).flatMap nativeObservation at seen
      rw [List.flatMap_cons, List.mem_append] at seen
      rcases seen with f | d
      · exact grantFullFetches fetch exec even _ f
      obtain ⟨event, member, hit⟩ := List.mem_flatMap.mp d
      have grant := grantData (op := ins.op) valid data
        (fun e h => List.all_eq_true.mp allowed e (List.mem_cons_of_mem _ h)) event member
      cases event with
      | fetch pc width =>
        generalize ins.op = op at member
        cases op <;> simp [Op.accesses] at member
      | read | write =>
        simp only [nativeObservation, List.mem_singleton] at hit
        exact hit ▸ grant
    | _ => exact onlyFetch _

private theorem executeFour {base : Addr} {s : CPU} {op : Keccak256.RISCV64.Op}
    (decoded : Keccak256.RISCV64.decodeAt (s.pc - base).toNat = some op)
    (exec : s.mem.canExec base (byteLength instructions + 2) = true) :
    s.mem.canExec s.pc 4 = true := by
  obtain ⟨site⟩ := siteOfDecoded decoded
  have member : site.bytes ∈ instructions := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have packed := Keccak256.RISCV64.keccak_chunks_packed _ member
  have low : 2 ≤ site.bytes.size := by unfold ChunkPacked at packed; split at packed <;> omega
  have pos : (s.pc - base).toNat = byteLength site.before := by simpa using site.address
  have whole : byteLength instructions = (s.pc - base).toNat + site.bytes.size + byteLength site.after := by
    simpa [byteLength, pos, Nat.add_assoc] using congrArg byteLength site.partition
  apply (allPerm_true_iff s.mem (·.x) s.pc 4).mpr
  intro j hj
  nth_rw 1 [← address_reconstruct base s.pc]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff s.mem (·.x) _ _).mp exec _ (by omega)

inductive VirtualKeccakTrace (layout : TranslatedMemory) {P : Addr → Prop} (schedule : MemorySchedule P)
    {ordinary : Addr → Prop} (physical : Nat → Option (PeerWrite layout ordinary)) :
    Nat → Nat → RegisterMachine → CPU → List Access → RegisterMachine → CPU → Prop where
  | nil (tick : Nat) (m : RegisterMachine) (s : CPU) : VirtualKeccakTrace layout schedule physical tick 0 m s [] m s
  | cons {tick : Nat} {m peer next final : RegisterMachine} {s out : CPU}
      {count : Nat} {op : Keccak256.RISCV64.Op} {ast : instruction} {tail : List Access}
      (before : VirtualState layout m s)
      (actualPeer : peer = applyPeer m (physical tick))
      (advance : VirtualState layout peer (s.write (schedule.advance tick s)))
      (peerSystem : SystemRegistersAgree m peer) (peerFrame : RAMFrame ordinary m peer)
      (peerEffects : NativeEffects m peer)
      (fetchAuthority : FetchAuthority layout peer (s.write (schedule.advance tick s)))
      (dataAuthority : VirtualData layout
        (setNextPC peer ((s.write (schedule.advance tick s)).advance op.width).pc)
        (s.write (schedule.advance tick s)))
      (fetched : stepScalar.run peer = .ok (some ast) next)
      (ownWrites : RAMFrame layout.owned peer next)
      (ownEffects : NativeEffects peer next)
      (projected : keccakInstruction (op.width, ast) = some op)
      (granted : ∀ a ∈ (op.observations (s.write (schedule.advance tick s))).flatMap nativeObservation,
        ObservationGranted layout peer (s.write (schedule.advance tick s)) op.width a)
      (rest : VirtualKeccakTrace layout schedule physical (tick + 1) count next (op.step (s.write (schedule.advance tick s)))
        tail final out) :
    VirtualKeccakTrace layout schedule physical tick (count + 1) m s (op.observations (s.write (schedule.advance tick s)) ++ tail) final out

structure VirtualKeccakPlatform {P : Addr → Prop} (env : MemorySchedule P) (layout : TranslatedMemory)
    (ordinary : Addr → Prop) (entered : RegisterMachine) (initial : CPU) where
  platform : PeerPlatform layout ordinary entered initial
  physical : Nat → Option (PeerWrite layout ordinary)
  peer : ∀ tick (s : CPU) m, SystemRegistersAgree entered m → RAMFrame ordinary entered m →
    VirtualState layout m s → ∃ next, next = applyPeer m (physical tick) ∧
      VirtualState layout next (s.write (env.advance tick s)) ∧
      SystemRegistersAgree m next ∧ RAMFrame ordinary m next ∧
      NativeEffects m next ∧ ∀ a, (env.advance tick s).perm a = s.mem.perm a

def identitySchedule (P : Addr → Prop) : MemorySchedule P :=
  ⟨fun _ s => s.mem, fun _ _ _ _ => rfl⟩

def VirtualKeccakPlatform.ofPhysical {P : Addr → Prop} {layout : TranslatedMemory}
    {ordinary : Addr → Prop} {m : RegisterMachine} {s : CPU}
    (platform : PeerPlatform layout ordinary m s) (physical : Nat → Option (PeerWrite layout ordinary)) :
    VirtualKeccakPlatform (identitySchedule P) layout ordinary m s := by
  refine ⟨platform,physical,?_⟩
  intro tick before state _ _ view
  have same : before.write ((identitySchedule P).advance tick before) = before := by cases before; rfl
  have unchanged : NativeEffects state (applyPeer state (physical tick)) := by
    cases physical tick <;> exact ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨applyPeer state (physical tick),rfl,same.symm ▸ applyPeer_view view (physical tick),
    applyPeer_sys state (physical tick),applyPeer_frame state (physical tick),unchanged,fun _ => rfl⟩

theorem execute_virtual_keccak {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {entryMachine m : RegisterMachine} {initial s out : CPU}
    {tick : Nat} {code : List Keccak256.RISCV64.Op} {events : List Access}
    (path : ScheduledExecution base env tick s code events out)
    (platform : VirtualKeccakPlatform env layout ordinary entryMachine initial)
    (ready : SystemRegistersAgree entryMachine m) (permissions : SamePermission initial s)
    (owned : RAMFrame ordinary entryMachine m) (view : VirtualState layout m s)
    (image : loaded base s) (protect : ImageReadOnly base s)
    (exec : s.mem.canExec base (byteLength instructions + 2) = true)
    (held : ∀ j < byteLength instructions + 2, P (base + BitVec.ofNat 64 j)) :
    ∃ final, VirtualKeccakTrace layout env platform.physical tick code.length m s events final out ∧ VirtualState layout final out ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ NativeEffects m final := by
  induction path generalizing m with
  | nil =>
    exact ⟨m, .nil .., view, fun _ _ => rfl, RAMFrame.refl _ _, NativeEffects.refl _⟩
  | @step tick s out op code tail step grant later ih =>
    let current := s.write (env.advance tick s)
    obtain ⟨peer, actualPeer, peerView, peerSystem, peerFrame, peerEffects, peerPerms⟩ :=
      platform.peer tick s m ready owned view
    have startSystem := ready.trans peerSystem
    have startFrame := owned.trans peerFrame
    have startPerms : SamePermission initial current := fun a => (permissions a).trans (peerPerms a).symm
    obtain ⟨fetch, data⟩ := platform.platform.ram peer current startSystem startPerms startFrame peerView
    have advanced := platform.platform.native _ (startSystem.trans
      (SystemRegistersAgree.setNextPC peer (current.advance op.width).pc))
    have cells (j : Nat) (hj : j < byteLength instructions + 2) :=
      env.preserves tick s _ (held j hj)
    have image' : loaded base current := fun j hj =>
      (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells j (by omega)).symm)).trans (image j hj)
    have ro : ImageReadOnly base current := by
      intro j hj
      change (((env.advance tick s).perm _).w && !((env.advance tick s).perm _).x) = false
      have h := cells j (by omega)
      change (s.mem.cells _) = (env.advance tick s).cells _ at h
      simpa only [Arm64.Memory.perm, ← h] using protect j hj
    have executable : current.mem.canExec base (byteLength instructions + 2) = true :=
      (Crypto.ARM64.Imported.canExec_cells_eq s.mem _ base _ cells).symm.trans exec
    let offset := (current.pc-base).toNat
    have atPC : current.pc = base + BitVec.ofNat 64 offset := (address_reconstruct _ _).symm
    obtain ⟨expected, decoded, _⟩ := Option.bind_eq_some_iff.mp step
    have live := Keccak256.RISCV64.fetch_loaded image' atPC (current.pc-base).isLt decoded
    have exactOp := Option.some.inj (live.symm.trans step)
    subst expected
    have head : Access.fetch current.pc op.width ∈ op.observations current := by
      cases op with
      | core i => cases i <;> exact List.mem_cons_self
      | xorImmediate => exact List.mem_cons_self
    have even : current.pc.toNat % 2 = 0 :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp grant _ head)).1
    obtain ⟨ast,after,fetched,projection,afterView,afterSystem,afterFrame,afterEffects⟩ :=
      virtualKeccakFetched peerView (platform.platform.native _ startSystem) advanced fetch (data _)
        image' decoded even (executeFour decoded executable) grant
    have nextImage : loaded base (op.step current) := fun j hj =>
      (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (op.protect current _ grant (ro j hj)))).trans (image' j hj)
    have nextRO : ImageReadOnly base (op.step current) := by
      intro j h
      simp only [op.mem_perm]
      exact ro j h
    have nextExec : (op.step current).mem.canExec base (byteLength instructions + 2) = true := by
      apply (allPerm_true_iff _ (·.x) _ _).mpr
      intro j hj
      rw [op.mem_perm]
      exact (allPerm_true_iff _ (·.x) _ _).mp executable j hj
    have ordinaryWrites := frame_widen afterFrame platform.platform.ownsOrdinary
    obtain ⟨final,trace,finalView,endSys,endFrame,endEffects⟩ :=
      ih (startSystem.trans afterSystem) (fun a => (startPerms a).trans (op.mem_perm current a).symm)
        (startFrame.trans ordinaryWrites) afterView nextImage nextRO nextExec
    have granted := keccak_observations (virtual_valid decoded) even fetch (data _) (executeFour decoded executable) grant
    exact ⟨final,.cons view actualPeer peerView peerSystem peerFrame peerEffects fetch (data _) fetched
      afterFrame afterEffects projection granted trace,finalView,
      peerSystem.trans (afterSystem.trans endSys),peerFrame.trans (ordinaryWrites.trans endFrame),
      peerEffects.trans (afterEffects.trans endEffects)⟩

end Discv5.Hash.RISCV64
