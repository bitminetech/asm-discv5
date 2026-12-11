import ImportedProofs.Discv5SendWhoareyouARM64.Scope

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Baseline Crypto.AES128CTR.ARM64
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay LinkedOperation localInstruction)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 8192

def LinkedImages (s : State) (copy ctr send : Address) (calls : CallWords) (img : Program) : Prop :=
  img = program calls s.pc ∨ img = Discv5.Copy.ARM64.program copy ∨
    (∃ routine : CtrRoutine, img = routine.program ctr) ∨
    img = Discv5.SendPacket.ARM64.program send ∨
    img = Discv5.Action.ARM64.program (Discv5.SendPacket.ARM64.actionPC send) ∨
    img = Discv5.Zero.ARM64.program (Discv5.Action.ARM64.childBase (Discv5.SendPacket.ARM64.actionPC send)) ∨
    img = Discv5.Copy.ARM64.program (Discv5.SendPacket.ARM64.copyPC send)

inductive Interleaved (images : Program → Prop) {permission : BorrowScope}
    (env : BorrowEnvironment permission (fun _ => True)) :
    Nat → State → List InstructionObservation → State → Prop where
  | nil (tick : Nat) (s : State) : Interleaved images env tick s [] s
  | step {image : Program} {tick : Nat} {s out : State} {op : Instr} {rest : List InstructionObservation}
      (available : images image)
      (opcode : LinkedOperation op)
      (running : (env.advance tick s).status = .Running)
      (fetched : image.fetchMem (env.advance tick s).mem (env.advance tick s).pc = some op)
      (global : GlobalTail (execute op (env.advance tick s)) = GlobalTail (env.advance tick s))
      (grant : CallAccess permission (observedAccessEvent (instructionObservation op (env.advance tick s))))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (later : Interleaved images env (tick + 1) (execute op (env.advance tick s)) rest out) :
      Interleaved images env tick s (instructionObservation op (env.advance tick s) :: rest) out

theorem Interleaved.append {images : Program → Prop} {permission : BorrowScope}
    {env : BorrowEnvironment permission (fun _ => True)} {s mid out : State} {tick : Nat}
    {one two : List InstructionObservation} (first : Interleaved images env tick s one mid)
    (second : Interleaved images env (tick + one.length) mid two out) :
    Interleaved images env tick s (one ++ two) out := by
  induction first with
  | nil => exact second
  | step available opcode running fetched global grant safe _ ih =>
    apply Interleaved.step available opcode running fetched global grant safe
    apply ih
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using second

theorem Interleaved.accesses {images : Program → Prop} {permission : BorrowScope}
    {env : BorrowEnvironment permission (fun _ => True)} {tick : Nat} {s t : State}
    {events : List InstructionObservation} (path : Interleaved images env tick s events t) :
    ∀ event ∈ events, CallAccess permission (observedAccessEvent event) := by
  induction path with
  | nil => simp
  | step _ _ _ _ _ grant _ _ ih =>
    intro event present
    rcases List.mem_cons.mp present with eq | tail
    · rw [eq]; exact grant
    · exact ih event tail

/-- Under the same peer schedule an exact number of retired instructions
determines the native trace and state. -/
theorem Interleaved.unique {images : Program → Prop} {permission : BorrowScope}
    {env : BorrowEnvironment permission (fun _ => True)} {tick : Nat} {s t u : State}
    {events other : List InstructionObservation} (first : Interleaved images env tick s events t)
    (second : Interleaved images env tick s other u) (length : events.length = other.length) :
    events = other ∧ t = u := by
  induction first generalizing other u with
  | nil =>
    cases second with
    | nil => exact ⟨rfl, rfl⟩
    | step => simp at length
  | @step image tick initial final op tail available admitted running fetched global grant safe later ih =>
    cases second with
    | nil => simp at length
    | @step _ _ _ _ op' tail' _ _ _ fetched' _ _ _ later' =>
      have eq := fetched_instruction fetched fetched'
      subst op'
      obtain ⟨rfl, rfl⟩ := ih later' (by simp only [List.length_cons] at length; omega)
      exact ⟨rfl, rfl⟩

def Interleaved.finishTick {images : Program → Prop} {permission : BorrowScope}
    {env : BorrowEnvironment permission (fun _ => True)} {s out : State} {tick : Nat}
    {events : List InstructionObservation} (_path : Interleaved images env tick s events out) : Nat :=
  tick + events.length

theorem Scheduled.interleaved {image : Program} {images : Program → Prop} {permission : BorrowScope}
    {env : BorrowEnvironment permission (fun _ => True)} {tick : Nat} {s out : State}
    {events : List InstructionObservation} (scheduled : Scheduled image env tick s events out)
    (available : images image) : Interleaved images env tick s events out := by
  induction scheduled with
  | nil => exact .nil _ _
  | step op live fetched global grant safe _ ih => exact .step available op live fetched global grant safe ih

theorem interleaved_ctr {ctr : Address} {images : Program → Prop} {permission : BorrowScope}
    {env : BorrowEnvironment permission (fun _ => True)} {tick : Nat} {s out : State}
    {events : List InstructionObservation} (scheduled : CtrSchedule ctr env tick s events out)
    (available : ∀ r : CtrRoutine, images (r.program ctr))
    (access : ∀ e ∈ events, CallAccess permission (observedAccessEvent e)) : Interleaved images env tick s events out := by
  induction scheduled with
  | nil => exact .nil _ _
  | @step _ _ _ _ r _ op live _ fetched global safe _ ih =>
    exact .step (available r) op live fetched global (access _ List.mem_cons_self) safe
      (ih fun e h => access e (List.mem_cons_of_mem _ h))

theorem admitted_fragment (fragment : Fragment) : ∀ op ∈ fragment.operations, LinkedOperation op := by
  have all : fragment.operations.all localInstruction = true := by
    cases fragment <;> decide +kernel
  exact fun op present => .localStep (List.all_eq_true.mp all op present)

private theorem admitted_branch (off : Address) : ∀ op ∈ [Instr.bl off], LinkedOperation op := by
  intro op h
  simp only [List.mem_singleton] at h
  subst op
  exact .call off

private theorem call_access_monotone {small big : BorrowScope} {event : AccessEvent}
    (read : ∀ p, small.protected p → big.protected p)
    (write : ∀ p, small.exclusive p → big.exclusive p)
    (granted : CallAccess small event) : CallAccess big event :=
  ⟨fun p h => read p (granted.1 p h), fun p h => write p (granted.2.1 p h), granted.2.2⟩

def Transcript.prefixLength (trace : Transcript) : Nat :=
  trace.headerSetup.length + trace.headerBL.length + trace.headerCopy.length +
    trace.maskSetup.length + trace.maskBL.length + trace.aes.length +
    trace.ivSetup.length + trace.ivBL.length + trace.ivCopy.length +
    trace.packetSetup.length + trace.packetBL.length + trace.packetCopy.length +
    trace.sendSetup.length + trace.sendBL.length

/-- The exact prefix ending at the linked SendPacket call, including a peer
step before each wrapper, Copy, and AES instruction. -/
theorem scheduled_prefix {s final : State} {copy ctr send : Address} {calls : CallWords}
    {actual : Nat} {challenge : Challenge} {trace : Transcript} {mid : Boundaries}
    (entry : Entry s copy ctr send calls challenge actual)
    (ran : Executes s final copy ctr send calls trace mid)
    (admitted : CallsAdmitted s copy send actual mid) (facts : PhaseFacts s ctr challenge trace mid)
    (env : BorrowEnvironment (scope s copy ctr send calls) (fun _ => True)) :
    ∃ out, ∃ (path : List InstructionObservation), Interleaved (LinkedImages s copy ctr send calls) env 0 s path out ∧
      CPUProjection (mid.queue send) = CPUProjection out ∧
      SameCellsOn (scope s copy ctr send calls).protected (mid.queue send).mem out.mem ∧ path.length = trace.prefixLength := by
  let own := program calls s.pc
  let permission := scope s copy ctr send calls
  let images := LinkedImages s copy ctr send calls
  have code (p) (h : Within own.base own.code.length p) : permission.shared p := .inl h
  have stackOwned (p) (h : (stack s).Contains p) : permission.exclusive p := .inl h
  have scratchOwned (p) (h : (scratch s).Contains p) : permission.exclusive p := .inr (.inl h)
  have ownAvailable : images own := .inl rfl
  have copyAvailable : images (Discv5.Copy.ARM64.program copy) := .inr (.inl rfl)
  have aesAvailable (r : CtrRoutine) : images (r.program ctr) := .inr (.inr (.inl ⟨r, rfl⟩))
  have hcopy := copy_header_scope entry.prep
  have icopy := copy_iv_scope (copy := copy) (send := send) (calls := calls) entry.prep.scratchLoan entry.prep.challengeLoan facts
  have pcopy := copy_packet_scope entry.prep.scratchLoan ran admitted facts
  have aScope := aes_scope entry.prep facts.header
  have aAccess (event) (h : event ∈ trace.aes) : CallAccess permission (observedAccessEvent event) :=
    call_access_monotone aScope.1 aScope.2 (facts.aesAccess event h)
  let hArgs := header_args s copy
  let iArgs := iv_args mid.afterMask copy
  let pArgs := masked_args mid.afterIV copy
  have hPC : (called (headerPrepared s) copy).pc = copy := hArgs.1
  have iPC : (called (ivPrepared mid.afterMask) copy).pc = copy := iArgs.1
  have pPC : (called (maskedPrepared mid.afterIV) copy).pc = copy := pArgs.1
  obtain ⟨a, enter, aCPU, aCells⟩ := schedule_fragment ran.headerSetup env
    (admitted_fragment .prepareHeader) (prologue_accesses entry.prep ran.headerSetup code stackOwned scratchOwned)
    0 s rfl (fun _ _ => rfl)
  have entered := enter.interleaved ownAvailable
  obtain ⟨b, firstCall, bCPU, bCells⟩ := schedule_without_data ran.headerBL env
    (admitted_branch _) (call_has_no_data _) code entered.finishTick a aCPU aCells
  have preHeader := entered.append (firstCall.interleaved ownAvailable)
  obtain ⟨c, _, headerDone, headerCount, cCPU, cCells, _⟩ := schedule_copy admitted.header ran.headerCopy env
    hcopy.1 hcopy.2.1 hcopy.2.2 preHeader.finishTick b bCPU bCells
  rw [hPC] at headerDone
  have afterHeader := preHeader.append (headerDone.interleaved copyAvailable)
  obtain ⟨d, prepareMask, dCPU, dCells⟩ := schedule_without_data ran.maskSetup env
    (admitted_fragment .prepareMask) (registers_only _ (by simp)) code afterHeader.finishTick c cCPU cCells
  have beforeMaskCall := afterHeader.append (prepareMask.interleaved ownAvailable)
  obtain ⟨e, maskCall, eCPU, eCells⟩ := schedule_without_data ran.maskBL env
    (admitted_branch _) (call_has_no_data _) code beforeMaskCall.finishTick d dCPU dCells
  have intoMask := beforeMaskCall.append (maskCall.interleaved ownAvailable)
  obtain ⟨f, aes, fCPU, fCells⟩ := schedule_of_accesses ran.aes env aAccess intoMask.finishTick e eCPU eCells
  have afterMask := intoMask.append (interleaved_ctr aes aesAvailable aAccess)
  obtain ⟨g, prepareIV, gCPU, gCells⟩ := schedule_fragment ran.ivSetup env
    (admitted_fragment .prepareIV) (packet_setup_accesses entry.prep.scratchLoan facts.mask ran.ivSetup code scratchOwned)
    afterMask.finishTick f fCPU fCells
  have beforeIVCall := afterMask.append (prepareIV.interleaved ownAvailable)
  obtain ⟨h, ivCall, hCPU, hCells⟩ := schedule_without_data ran.ivBL env
    (admitted_branch _) (call_has_no_data _) code beforeIVCall.finishTick g gCPU gCells
  have intoIV := beforeIVCall.append (ivCall.interleaved ownAvailable)
  obtain ⟨i, _, ivDone, ivCount, iCPU, iCells, _⟩ := schedule_copy admitted.iv ran.ivCopy env
    icopy.1 icopy.2.1 icopy.2.2 intoIV.finishTick h hCPU hCells
  rw [iPC] at ivDone
  have afterIV := intoIV.append (ivDone.interleaved copyAvailable)
  obtain ⟨j, preparePacket, jCPU, jCells⟩ := schedule_without_data ran.packetSetup env
    (admitted_fragment .prepareMasked) (registers_only _ (by simp)) code afterIV.finishTick i iCPU iCells
  have beforePacketCall := afterIV.append (preparePacket.interleaved ownAvailable)
  obtain ⟨k, packetCall, kCPU, kCells⟩ := schedule_without_data ran.packetBL env
    (admitted_branch _) (call_has_no_data _) code beforePacketCall.finishTick j jCPU jCells
  have intoPacket := beforePacketCall.append (packetCall.interleaved ownAvailable)
  obtain ⟨l, _, packetDone, packetCount, lCPU, lCells, _⟩ := schedule_copy admitted.packet ran.packetCopy env
    pcopy.1 pcopy.2.1 pcopy.2.2 intoPacket.finishTick k kCPU kCells
  rw [pPC] at packetDone
  have afterPacket := intoPacket.append (packetDone.interleaved copyAvailable)
  obtain ⟨m, prepareSend, mCPU, mCells⟩ := schedule_without_data ran.sendSetup env
    (admitted_fragment .prepareSend) (registers_only _ (by simp)) code afterPacket.finishTick l lCPU lCells
  have beforeSend := afterPacket.append (prepareSend.interleaved ownAvailable)
  obtain ⟨out, sendCall, outCPU, outCells⟩ := schedule_without_data ran.sendBL env
    (admitted_branch _) (call_has_no_data _) code beforeSend.finishTick m mCPU mCells
  refine ⟨out, _, beforeSend.append (sendCall.interleaved ownAvailable), outCPU, outCells, ?_⟩
  simp only [Transcript.prefixLength, List.length_append, headerCount, ivCount, packetCount]

end Discv5.SendWhoareyou.ARM64
