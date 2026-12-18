import ImportedProofs.Discv5HKDFExtract.RISCV64
import ImportedProofs.Discv5HKDFExtract.UserDecode.TraceOwnership
import ImportedProofs.Discv5ReseedRISCV64.Trace

namespace Discv5.Imported.HKDFExtract.RISCV64.User

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline Crypto.Reference Crypto.HKDFSHA256.RISCV64
open Crypto.HMACSHA256.RISCV64 (NativeEnvironment EntryTrace EntryPublic entry_same_trace entryStepBound
  ScheduledExecution CostedScheduledExecution LinkedTimingProfile scheduled_equal_timing linkedCode shaAddress
  frameSlot instructionUnits)
open Crypto.ARM64.Imported (memoryBytes32 caller_region_contains_offset write64_cells_outside allPerm_true_iff address_reconstruct)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 500000
set_option maxHeartbeats 5000000

/-- The exact modeled Linux User loader and live caller grants. Padded
instruction-fetch words use the actual translation independently of the
logical routine extent. Peers range over every permitted exterior RAM write. -/
structure LinuxEnvironment {P : Addr → Prop} (initial : CPU) (base : Addr)
    (schedule : MemorySchedule P) where
  layout : TranslatedMemory
  ordinary : Addr → Prop
  entered : RegisterMachine
  view : VirtualState layout entered initial
  platform : PeerPlatform layout ordinary entered initial
  localText : ∀ m s, SystemRegistersAgree entered m → SamePermission initial s →
    RAMFrame ordinary entered m → VirtualState layout m s → LocalTextAuthority base layout m s
  shaPadded : initial.mem.canExec (shaAddress base) (codeEnd + 2) = true
  samePermission : ∀ n q, SamePermission q (q.write (schedule.advance n q))
  keepsObserved : ∀ a, layout.observed a → ∀ n q,
    (schedule.advance n q).cells a = q.mem.cells a
  observesPRK : ∀ i : Fin 32, layout.observed (initial.reg 13#5 + BitVec.ofNat 64 i.val)
  peer : Nat → Option (PeerWrite layout ordinary)

def LinuxEnvironment.peers {base : Addr} {P : Addr → Prop} {initial : CPU} {schedule : MemorySchedule P}
    (env : LinuxEnvironment initial base schedule)
    (events : List (List Access)) : List (Option (PeerWrite env.layout env.ordinary)) :=
  List.ofFn fun (i : Fin events.length) => env.peer i.val

def physicalPRK (layout : TranslatedMemory) (m : RegisterMachine) (address : Addr) :
    Vector (BitVec 8) 32 :=
  Vector.ofFn fun i => (m.mem[(layout.backing (address + BitVec.ofNat 64 i.val)).toNat]?).getD 0

def publicTrace (events : List (List Access)) : List Access :=
  events.flatten.flatMap nativeObservation

theorem retirement_count {base : Addr} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m final : RegisterMachine} {s out : CPU} {peers : List (Option (PeerWrite layout ordinary))}
    {events : List (List Access)} {asts : List instruction}
    (run : UserTrace base layout ordinary m s peers events asts final out) :
    asts.length = events.length := by
  induction run with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp only [List.length_cons, ih]

theorem retirement_effects {base : Addr} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m final : RegisterMachine} {s out : CPU} {peers : List (Option (PeerWrite layout ordinary))}
    {events : List (List Access)} {asts : List instruction}
    (run : UserTrace base layout ordinary m s peers events asts final out) :
    NativeEffects m final := by
  induction run with
  | nil => exact NativeEffects.refl _
  | @cons m next final s resumed after out peer peers event events ast asts
      symbolic before retired effects tail ih =>
    have peerEffects : NativeEffects m (applyPeer m peer) := by
      cases peer <;> exact ⟨rfl, rfl, rfl, rfl⟩
    exact peerEffects.trans (effects.trans ih)

theorem peer_read_frame {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m : RegisterMachine} {mem : Crypto.RISCV64.Memory} {a : Addr} {n : Nat} {access}
    (peer : PeerWrite layout ordinary) (grant : VirtualRead layout m mem a n access) :
    ∀ i < n, layout.backing a + BitVec.ofNat 64 i ≠ peer.physical := by
  intro i inside
  rw [← grant.consecutive i inside]
  exact peer.apart _ (grant.observedBytes i inside)

structure Execution {base : Addr} (c : ExtractInvocation base) (symbolic : NativeEnvironment c.scope c.state)
    (env : LinuxEnvironment c.state base symbolic.schedule)
    (out : CPU) (m : RegisterMachine) (events : List (List Access)) (asts : List instruction) : Prop where
  scheduled : ScheduledExecution base symbolic.schedule 0 c.state events out
  retires : UserTrace base env.layout env.ordinary env.entered c.state (env.peers events) events asts m out
  retiredCount : asts.length = events.length
  nativeEffects : NativeEffects env.entered m
  budget : events.length ≤ entryStepBound c.salt.bytes.size c.ikm.bytes.size c.capacity + 6
  nativeView : VirtualState env.layout m out
  nativeSystem : SystemRegistersAgree env.entered m
  nativeFrame : RAMFrame env.ordinary env.entered m
  permissions : SamePermission c.state out
  result : ExtractResult base c.state out c.salt c.ikm c.capacity c.scope.protected
  access : ∀ e ∈ events, ∀ a ∈ e, CallAccess c.scope (memoryEvent a)
  raceFree : ∀ e ∈ events, ∀ a ∈ e, ∀ tick state,
    ¬ DataRace (memoryEvent a) (symbolic.effect tick state)
  status : readGpr m 10#5 = some (out.reg 10#5)
  returnAddress : m.regs.get? .PC = some (c.state.reg 1#5)
  stackPointer : readGpr m 2#5 = some (c.state.reg 2#5)
  saved : ∀ i : Fin 13, readGpr m (frameSlot i.val).register = some (c.state.reg (frameSlot i.val).register)
  output : Output c.salt c.ikm c.capacity (out.reg 10#5) (physicalPRK env.layout m (c.state.reg 13#5))

private theorem lift_call {base : Addr} (c : ExtractInvocation base) (symbolic : NativeEnvironment c.scope c.state)
    (env : LinuxEnvironment c.state base symbolic.schedule)
    {out : CPU} {inner : List (List Access)}
    (scheduled : ScheduledExecution base symbolic.schedule 0 c.state (c.events inner) out)
    (budget : (c.events inner).length ≤ entryStepBound c.salt.bytes.size c.ikm.bytes.size c.capacity + 6)
    (result : ExtractResult base c.state out c.salt c.ikm c.capacity c.scope.protected)
    (access : ∀ e ∈ c.events inner, ∀ a ∈ e, CallAccess c.scope (memoryEvent a))
    (trace : EntryTrace base (extractCallee base c.state) c.salt c.ikm c.capacity inner) :
    ∃ m asts, Execution c symbolic env out m (c.events inner) asts := by
  have sameMem : ∀ p, (extractCallee base c.state).mem.perm p = c.state.mem.perm p := by
    intro p
    change (c.state.mem.write64 (extractStack c.state) (c.state.reg 1#5)).perm p = _
    simp only [Arm64.Memory.write64, Crypto.ARM64.Imported.perm_write8]
  let code := c.caller.callee.shaCode
  have readonly : ImageReadOnly (shaAddress base) c.state.mem := by
    intro i hi
    have ro := code.readonly i hi
    have h := sameMem (shaAddress base + BitVec.ofNat 64 i)
    change (((extractCallee base c.state).mem.perm (shaAddress base + BitVec.ofNat 64 i)).w &&
      !((extractCallee base c.state).mem.perm (shaAddress base + BitVec.ofNat 64 i)).x) = false at ro
    rw [h] at ro
    exact ro
  have sameImage (i : Nat) (inside : i < image.size) :
      (extractCallee base c.state).mem.cells (shaAddress base + BitVec.ofNat 64 i) =
        c.state.mem.cells (shaAddress base + BitVec.ofNat 64 i) := by
    let p := shaAddress base + BitVec.ofNat 64 i
    change (c.state.mem.write64 (extractStack c.state) (c.state.reg 1#5)).cells p = c.state.mem.cells p
    apply write64_cells_outside
    by_contra hit
    have inSlot : (p - extractStack c.state).toNat < 8 := Nat.lt_of_not_ge hit
    have writable := (allPerm_true_iff c.state.mem (fun p => p.w && !p.x) _ _).mp
      c.caller.write _ inSlot
    rw [address_reconstruct (extractStack c.state) p] at writable
    exact Bool.noConfusion (writable.symm.trans (readonly i inside))
  have text : SHAText base c.state := by
    refine ⟨?_, readonly, env.shaPadded⟩
    intro i hi
    exact (Crypto.ARM64.Imported.read8_of_cell _ (sameImage i hi)).symm.trans (code.loaded i hi)
  have scope (p : Addr) (inside : InSHAImage base p) : c.scope.protected p := by
    obtain ⟨i, hi, rfl⟩ := inside
    exact .inl (.inl (.inl (caller_region_contains_offset _ code.valid i hi)))
  have shaFits : (shaAddress base).toNat + image.size ≤ 2^64 := code.valid
  obtain ⟨m, asts, ran, view, sys, ram, rights⟩ :=
    replay_user scheduled (extract_trace_owned c trace) text scope shaFits code.aligned env.samePermission
      env.keepsObserved env.localText env.platform env.view (fun _ _ => rfl) (fun _ => rfl)
      (RAMFrame.refl _ _) (env.peers (c.events inner)) (List.length_ofFn)
  have packed : physicalPRK env.layout m (c.state.reg 13#5) = memoryBytes32 out.mem (c.state.reg 13#5) := by
    apply Vector.ext
    intro i hi
    simp only [physicalPRK, memoryBytes32, Vector.getElem_ofFn]
    exact view.ram _ (env.observesPRK ⟨i,hi⟩)
  exact ⟨m, asts, ⟨scheduled, ran, retirement_count ran, retirement_effects ran, budget, view, sys, ram, rights, result, access,
    fun e h a ha n s => borrow_accesses_race_free _ _ _ (access e h a ha) (symbolic.allowed n s),
    view.regs.gprs _, view.regs.pc.trans (congrArg some result.link),
    (view.regs.gprs _).trans (congrArg some result.sp),
    fun i => (view.regs.gprs _).trans (congrArg some (result.saved i)),
    by rw [packed]; exact output_from_native c.salt c.ikm c.capacity _ _ result.status result.mac⟩⟩

theorem equal {base : Addr} (c : ExtractInvocation base) (symbolic : NativeEnvironment c.scope c.state)
    (env : LinuxEnvironment c.state base symbolic.schedule) :
    ∃ out m events asts, Execution c symbolic env out m events asts := by
  obtain ⟨out, inner, run, budget, result, access, trace⟩ :=
    extract_execution_concurrent c symbolic
  obtain ⟨m, asts, raised⟩ := lift_call c symbolic env run budget result access trace
  exact ⟨out, m, c.events inner, asts, raised⟩

private theorem inputs_match (base : Addr) {s t : CPU} {saltA saltB ikmA ikmB : ByteList}
    (same : EntryPublic s t saltA saltB ikmA ikmB) :
    EntryPublic (extractCallee base s) (extractCallee base t) saltA saltB ikmA ikmB := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, same.keyOffset, same.keyCount, same.messageOffset, same.messageCount⟩
  · simp only [extractCallee_sp, extractStack, same.sp]
  · simp only [extractCallee_link]
  · simpa only [extractCallee_reg base _ 10#5 (by decide) (by decide) (by decide)] using same.key
  · simpa only [extractCallee_reg base _ 11#5 (by decide) (by decide) (by decide)] using same.message
  · simpa only [extractCallee_reg base _ 12#5 (by decide) (by decide) (by decide)] using same.scratch
  · simpa only [extractCallee_reg base _ 13#5 (by decide) (by decide) (by decide)] using same.mac

/-- Equal public input shape yields the same checked virtual control and RAM
observations, including the actual Sail fetch granules. The executions may
have different payloads, translations, and exterior peer schedules. -/
theorem public_equal {base : Addr} (a b : ExtractInvocation base)
    (syma : NativeEnvironment a.scope a.state) (symb : NativeEnvironment b.scope b.state)
    (left : LinuxEnvironment a.state base syma.schedule) (right : LinuxEnvironment b.state base symb.schedule)
    (same : EntryPublic a.state b.state a.salt b.salt a.ikm b.ikm) (cap : a.capacity = b.capacity)
    (timing : LinkedTimingProfile base) :
    ∃ outA outB mA mB eventsA eventsB astsA astsB cost,
      Execution a syma left outA mA eventsA astsA ∧ Execution b symb right outB mB eventsB astsB ∧
      eventsA = eventsB ∧ publicTrace eventsA = publicTrace eventsB ∧
      CostedScheduledExecution timing syma.schedule 0 a.state eventsA outA cost ∧
      CostedScheduledExecution timing symb.schedule 0 b.state eventsB outB cost := by
  obtain ⟨outA, innerA, ranA, boundA, resultA, accessA, traceA⟩ := extract_execution_concurrent a syma
  obtain ⟨outB, innerB, ranB, boundB, resultB, accessB, traceB⟩ := extract_execution_concurrent b symb
  have traceBMatch : EntryTrace base (extractCallee base b.state) b.salt b.ikm a.capacity innerB :=
    cap.symm ▸ traceB
  have inner := entry_same_trace traceA traceBMatch (inputs_match base same)
  have common : a.events innerA = b.events innerB := by
    simp only [ExtractInvocation.events, extractStack, same.sp, inner]
  obtain ⟨mA, xA, retiresA⟩ := lift_call a syma left ranA boundA resultA accessA traceA
  obtain ⟨mB, xB, retiresB⟩ := lift_call b symb right ranB boundB resultB accessB traceB
  have matched : ScheduledExecution base symb.schedule 0 b.state (a.events innerA) outB := common.symm ▸ ranB
  obtain ⟨cost, timeA, timeB⟩ := scheduled_equal_timing ranA matched
    (resultA.link.trans (same.link.trans resultB.link.symm)) timing
  exact ⟨outA, outB, mA, mB, _, _, xA, xB, cost, retiresA, retiresB, common,
    congrArg publicTrace common, timeA, common ▸ timeB⟩

theorem derive_keys_extract {base frame : Addr} {c : ExtractInvocation base}
    {challenge sharedPoint : ByteArray}
    (entry : Discv5.Imported.HKDFExtract.RISCV64.DeriveKeysEntry c frame challenge sharedPoint)
    (symbolic : NativeEnvironment c.scope c.state)
    (env : LinuxEnvironment c.state base symbolic.schedule) :
    ∃ out m events asts, Execution c symbolic env out m events asts ∧ readGpr m 10#5 = some 0#64 ∧
      packedOutput (physicalPRK env.layout m (frame + 312#64)) =
        EthLib.Cryptography.Hash.Hkdf.extract challenge sharedPoint := by
  obtain ⟨out, m, events, asts, ran⟩ := equal c symbolic env
  have room : hmacScratchRequired c.ikm ≤ c.capacity := by
    rw [entry.ikm, entry.scratchExtent]
    exact derive_keys_scratch_room sharedPoint entry.sharedPointLength
  have derived := ran.output.success room
  simp only [entry.salt, entry.ikm, entry.prkAddress, challengeList, sharedPointList] at derived
  exact ⟨out, m, events, asts, ran, ran.status.trans (congrArg some derived.1), derived.2⟩

abbrev Environment {base : Addr} (c : ExtractInvocation base) :=
  Σ symbolic : NativeEnvironment c.scope c.state, LinuxEnvironment c.state base symbolic.schedule

abbrev State := CPU × RegisterMachine × TranslatedMemory

def scheduled {base : Addr} (call : ExtractInvocation base) (env : Environment call)
    (events : List (List Access)) (out : State) : Prop :=
  ∃ asts, Execution call env.1 env.2 out.1 out.2.1 events asts ∧ out.2.2 = env.2.layout

def costed {base : Addr} (call : ExtractInvocation base) (env : Environment call)
    (profile : LinkedTimingProfile base) (events : List (List Access)) (out : State) (cost : Nat) : Prop :=
  scheduled call env events out ∧
    CostedScheduledExecution profile env.1.schedule 0 call.state events out.1 cost

def result {base : Addr} (call : ExtractInvocation base) (out : State) : Prop :=
  ExtractResult base call.state out.1 call.salt call.ikm call.capacity call.scope.protected ∧
  out.2.1.regs.get? .PC = some (call.state.reg 1#5) ∧
  readGpr out.2.1 2#5 = some (call.state.reg 2#5) ∧
  readGpr out.2.1 10#5 = some (out.1.reg 10#5) ∧
  (∀ i : Fin 13, readGpr out.2.1 (frameSlot i.val).register =
    some (call.state.reg (frameSlot i.val).register)) ∧
  Output call.salt call.ikm call.capacity (out.1.reg 10#5)
    (physicalPRK out.2.2 out.2.1 (call.state.reg 13#5))

/-- The shared stateless baseline instantiated with the actual Linux User
execution, rather than just the supplier's symbolic or Machine-mode run. -/
def specification : Crypto.HMACSHA256.BorrowedNative where
  State := State
  Event := List Access
  Call := ExtractInvocation
  Environment := Environment
  Profile := LinkedTimingProfile
  scope := ExtractInvocation.scope
  accesses event := event.map memoryEvent
  environmentAccess env tick out := env.1.effect tick out.1
  permittedEnvironment env tick out := env.1.allowed tick out.1
  result := result
  stepBound c := entryStepBound c.salt.bytes.size c.ikm.bytes.size c.capacity + 6
  scheduled := scheduled
  costed := costed
  samePublic a b := EntryPublic a.state b.state a.salt b.salt a.ikm b.ikm ∧ a.capacity = b.capacity

theorem baseline_equal : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ instructionUnits ?_
  · intro base c env
    obtain ⟨out, m, events, asts, ran⟩ := equal c env.1 env.2
    refine ⟨⟨out, m, env.2.layout⟩, events, ⟨asts, ran, rfl⟩, ran.budget,
      ⟨ran.result, ran.returnAddress, ran.stackPointer, ran.status, ran.saved, ran.output⟩, ?_⟩
    intro e present access touched
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp touched
    exact ran.access e present a ha
  · intro base a b left right same profile
    obtain ⟨outA, outB, mA, mB, eA, eB, xA, xB, cost, hA, hB, matchEvents, _, tA, tB⟩ :=
      public_equal a b left.1 right.1 left.2 right.2 same.1 same.2 profile
    cases matchEvents
    exact ⟨⟨outA, mA, left.2.layout⟩, ⟨outB, mB, right.2.layout⟩, eA, cost,
      ⟨⟨xA, hA, rfl⟩, tA⟩, ⟨⟨xB, hB, rfl⟩, tB⟩⟩
  · intro base c env profile events out cost h
    exact h.1

end Discv5.Imported.HKDFExtract.RISCV64.User
