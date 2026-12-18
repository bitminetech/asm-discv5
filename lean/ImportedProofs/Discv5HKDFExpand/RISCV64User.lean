import ImportedProofs.Discv5HKDFExpand.RISCV64
import ImportedProofs.Discv5HKDFExpand.UserDecode.Replay

namespace Discv5.Imported.HKDFExpand.RISCV64.User

open LeanRV64D
open Crypto.Baseline Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative EncodedByteList)
open Crypto.HKDFSHA256.RISCV64
open Crypto.HMACSHA256.RISCV64 (NativeEnvironment ScheduledExecution
  shaAddress frameSlot LinkedTimingProfile CostedScheduledExecution instructionUnits)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000
open Discv5.Imported.HKDFExtract.RISCV64.User (UserTrace SHAText InSHAImage)

/-- The linked caller and Linux address-space owner supply the virtual RAM
mapping, executable text with halfword-fetch padding, and User configuration. -/
structure Placement {base : Addr} (call : ExpandInvocation base)
    (env : NativeEnvironment call.scope call.state)
    (layout : TranslatedMemory) (ordinary : Addr → Prop) (m : RegisterMachine) : Prop where
  shaPadded : call.state.mem.canExec (shaAddress base) (codeEnd + 2) = true
  localText : ∀ current cpu, SystemRegistersAgree m current → SamePermission call.state cpu →
    RAMFrame ordinary m current → VirtualState layout current cpu → LocalTextAuthority base layout current cpu
  rights : ∀ n q, SamePermission q (q.write (env.schedule.advance n q))
  keepsObserved : ∀ a, layout.observed a → ∀ n q, (env.schedule.advance n q).cells a = q.mem.cells a
  observesOutput : ∀ p, call.buffers.output.Contains p → layout.observed p
  platform : PeerPlatform layout ordinary m call.state
  view : VirtualState layout m call.state

def schedulePeers {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (peer : Nat → Option (PeerWrite layout ordinary)) (count : Nat) :
    List (Option (PeerWrite layout ordinary)) :=
  (List.range count).map peer

theorem Placement.replay {base : Addr} {call : ExpandInvocation base} {env : NativeEnvironment call.scope call.state}
    {layout ordinary m} (place : Placement call env layout ordinary m) {out events}
    (path : ScheduledExecution base env.schedule 0 call.state events out)
    (peer : Nat → Option (PeerWrite layout ordinary)) :
    ∃ final asts, UserTrace base layout ordinary m call.state
        (schedulePeers peer events.length) events asts final out ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧
      RAMFrame ordinary m final ∧ SamePermission call.state out :=
  by
    let code := call.caller.shaCode
    have text : SHAText base call.state := ⟨code.loaded, code.readonly, place.shaPadded⟩
    have shaScope (p : Addr) (inside : InSHAImage base p) : call.scope.protected p := by
      obtain ⟨i, hi, rfl⟩ := inside
      have shaCell : (⟨shaAddress base, image.size⟩ : Region).Contains
          (shaAddress base + BitVec.ofNat 64 i) :=
        Crypto.ARM64.Imported.caller_region_contains_offset _ code.valid i hi
      exact .inl (.inl (.inr (.inr (.inr shaCell))))
    exact replay_user path text shaScope code.valid code.aligned place.rights place.keepsObserved
      place.localText place.platform place.view (fun _ _ => rfl) (fun _ => rfl)
      (RAMFrame.refl _ _) _ (by simp [schedulePeers])

structure Environment {base : Addr} (call : ExpandInvocation base) where
  native : NativeEnvironment call.scope call.state
  layout : TranslatedMemory
  ordinary : Addr → Prop
  initial : RegisterMachine
  placement : Placement call native layout ordinary initial
  peer : Nat → Option (PeerWrite layout ordinary)

def Executed {base : Addr} {call : ExpandInvocation base} (env : Environment call)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final asts,
    UserTrace base env.layout env.ordinary env.initial call.state
      (schedulePeers env.peer events.length) events asts final out ∧
    VirtualState env.layout final out ∧ SystemRegistersAgree env.initial final ∧
    RAMFrame env.ordinary env.initial final ∧ SamePermission call.state out

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := ExpandInvocation
  Environment := Environment
  Profile := LinkedTimingProfile
  scope := ExpandInvocation.scope
  accesses event := event.map memoryEvent
  environmentAccess env := env.native.effect
  permittedEnvironment env := env.native.allowed
  result := fun {_base} call out =>
    ExpandResult call.buffers call.state out call.prk call.info call.length call.scope.protected ∧
    result out.mem call.buffers call.prk call.info call.length (out.reg 10#5)
  stepBound call := expandStepBound call.prk.bytes.size call.info.bytes.size
  scheduled := fun {_base} call env events out =>
    ScheduledExecution _base env.native.schedule 0 call.state events out ∧ Executed env events out
  costed := fun {_base} call env profile events out cost =>
    CostedScheduledExecution profile env.native.schedule 0 call.state events out cost ∧ Executed env events out
  samePublic := ExpandInvocation.Public

/-- The complete imported baseline is realized by actual User-mode Sail
steps, including any admitted concurrent peer write before each instruction. -/
theorem equal : Stateless.Equal specification.requirements := by
  apply specification.equal _ _ instructionUnits
    (fun {_} _ _ _ _ _ _ run => ⟨run.1.erase, run.2⟩)
  · intro base call env
    obtain ⟨out, events, path, bound, checked, rights⟩ :=
      hkdf_expand.legacyEqual.referenceAndSafety call env.native
    exact ⟨out, events, ⟨path, env.placement.replay path env.peer⟩, bound,
      ⟨checked, result_from_native _ _ _ _ _ _ checked.status checked.success⟩, rights⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, outB, events, cost, runA, runB, _, _⟩ :=
      expand_timing_owned a b envA.native envB.native same profile
    exact ⟨outA, outB, events, cost, ⟨runA, envA.placement.replay runA.erase envA.peer⟩,
      ⟨runB, envB.placement.replay runB.erase envB.peer⟩⟩

theorem publicTrace {base : Addr} {left right : ExpandInvocation base}
    (same : left.Public right)
    {envL : NativeEnvironment left.scope left.state} {envR : NativeEnvironment right.scope right.state}
    {layoutL layoutR ordinaryL ordinaryR mL mR}
    (placeL : Placement left envL layoutL ordinaryL mL)
    (placeR : Placement right envR layoutR ordinaryR mR)
    (peerL : Nat → Option (PeerWrite layoutL ordinaryL))
    (peerR : Nat → Option (PeerWrite layoutR ordinaryR))
    (profile : LinkedTimingProfile base) :
    ∃ outL outR finalL finalR astsL astsR events cost,
      CostedScheduledExecution profile envL.schedule 0 left.state events outL cost ∧
      CostedScheduledExecution profile envR.schedule 0 right.state events outR cost ∧
      UserTrace base layoutL ordinaryL mL left.state (schedulePeers peerL events.length) events astsL finalL outL ∧
      UserTrace base layoutR ordinaryR mR right.state (schedulePeers peerR events.length) events astsR finalR outR := by
  obtain ⟨outL, outR, events, cost, leftRun, rightRun, _, _⟩ :=
    expand_timing_owned left right envL envR same profile
  obtain ⟨finalL, astsL, replayL, _, _, _, _⟩ := placeL.replay leftRun.erase peerL
  obtain ⟨finalR, astsR, replayR, _, _, _, _⟩ := placeR.replay rightRun.erase peerR
  exact ⟨outL, outR, finalL, finalR, astsL, astsR, events, cost, leftRun, rightRun, replayL, replayR⟩

def physicalByte (layout : TranslatedMemory) (m : RegisterMachine) (address : Addr) : BitVec 8 :=
  (m.mem[(layout.backing address).toNat]?).getD 0

structure NativeReturn (initial : CPU) (final : RegisterMachine) : Prop where
  status : readGpr final 10#5 = some 0
  stack : readGpr final 2#5 = some (initial.reg 2#5)
  pc : final.regs.get? .PC = some (initial.reg 1#5)
  saved : ∀ i : Fin 13, readGpr final (frameSlot i.val).register =
    some (initial.reg (frameSlot i.val).register)

theorem derive_keys_expand {base : Addr} {call : ExpandInvocation base} {key initiator recipient : ByteArray}
    (entry : Entry (frame call) call.buffers call.prk call.info call.length key initiator recipient)
    (env : NativeEnvironment call.scope call.state) {layout ordinary m}
    (place : Placement call env layout ordinary m) (peer : Nat → Option (PeerWrite layout ordinary)) :
    ∃ out events final asts,
      UserTrace base layout ordinary m call.state (schedulePeers peer events.length) events asts final out ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      SamePermission call.state out ∧
      events.length ≤ expandStepBound 32 90 ∧
      call.buffers.stack.bytes = 928 ∧
      ExpandResult call.buffers call.state out call.prk call.info call.length call.scope.protected ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess call.scope (memoryEvent a)) ∧
      NativeReturn call.state final ∧ ∃ payload,
        EthLib.Cryptography.Hash.Hkdf.expand key (protocolInfo initiator recipient) 32 = .ok payload ∧
        payload.size = 32 ∧ EncodedByteList out.mem (frame call + 696) ⟨56, 24, payload⟩ ∧
        ∀ i : Fin payload.size,
          physicalByte layout final (frame call + 696 + BitVec.ofNat 64 (24 + i.val)) =
            payload[i.val]!.toBitVec := by
  obtain ⟨out, events, path, bound, checked, access⟩ :=
    equal.referenceAndSafety call ⟨env, layout, ordinary, m, place, peer⟩
  obtain ⟨final, asts, run, view, system, physical, permission⟩ := path.2
  change events.length ≤ expandStepBound call.prk.bytes.size call.info.bytes.size at bound
  rw [entry.inputSizes.1, entry.inputSizes.2] at bound
  refine ⟨out, events, final, asts, run, view, system, physical, permission, bound,
    congrArg Region.bytes call.caller.stack_eq, checked.1, ?_, ?_⟩
  · intro e shown a seen
    exact access e shown (memoryEvent a) (List.mem_map_of_mem seen)
  · obtain ⟨zero, payload, reference, size, encoded⟩ := entry.output _ _ checked.2
    refine ⟨⟨(view.regs.gprs _).trans (congrArg some zero),
      (view.regs.gprs _).trans (congrArg some checked.1.sp),
      view.regs.pc.trans (congrArg some checked.1.pc),
      fun i => (view.regs.gprs _).trans (congrArg some (checked.1.saved i))⟩,
      payload, reference, size, encoded, ?_⟩
    intro i
    have located : call.buffers.output.Contains
        (frame call + 696 + BitVec.ofNat 64 (24 + i.val)) := by
      rw [← show call.buffers.output.base = frame call + 696 from congrArg Region.base entry.outputRegion]
      exact Crypto.ARM64.Imported.caller_region_contains_offset _ call.caller.valid.output _ (by
        have within := i.isLt
        have inside : i.val < 32 := Nat.lt_of_lt_of_eq within size
        rw [entry.outputRegion]
        change 24 + i.val < 56
        omega)
    exact (view.ram _ (place.observesOutput _ located)).trans (encoded.bytes i)

end Discv5.Imported.HKDFExpand.RISCV64.User
