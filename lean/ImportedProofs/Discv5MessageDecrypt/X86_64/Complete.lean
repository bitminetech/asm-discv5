import ImportedProofs.Discv5MessageDecrypt.X86_64.ReturnABI

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.AES128GCMAD.X86_64 (childAuthority Invocation)
open Crypto.AES128GCMAE.X86_64 (wrapperOutputCapacity)

def outputWrites (s : Cpu) (capacity sealedCount status : Nat) : Region :=
  regionSlice (messageBuffer s capacity) 8 (if status = 0 then 16 + (sealedCount - 16) else 0)

structure NativeResult (s out : Cpu) (capacity sealedCount : Nat) (result : Nat × Option ByteList) : Prop where
  abi : Returned s out
  platform : platformState out = platformState s
  status : out.regs.get .rax = BitVec.ofNat 64 result.1
  output : ∀ value, result.2 = some value → value.WellFormed ∧ value.size ≤ capacity ∧
    EncodedByteList (byteView out.mem) (messageBuffer s capacity).base value
  outputFrame : ∀ p, (messageBuffer s capacity).Contains p →
    ¬(outputWrites s capacity sealedCount result.1).Contains p → out.mem.read p = s.mem.read p
  outside : ∀ p, ¬(wrapperStack s).Contains p → ¬(messageBuffer s capacity).Contains p →
    out.mem.read p = s.mem.read p

private theorem translated_output (x : Nat × Option ByteList) : (translateStatus x).2 = x.2 := by
  unfold translateStatus
  split <;> rfl

private theorem translated_register {n : Nat} (fits : n < 2 ^ 64) (p : Option ByteList) :
    (if BitVec.ofNat 64 n = 3#64 then 7#64 else BitVec.ofNat 64 n) =
      BitVec.ofNat 64 (translateStatus (n, p)).1 := by
  have cmp : BitVec.ofNat 64 n = 3#64 ↔ n = 3 := by
    constructor
    · intro h
      have z := congrArg BitVec.toNat h
      change n % (2 ^ 64) = 3 at z
      rwa [Nat.mod_eq_of_lt fits] at z
    · rintro rfl
      rfl
  by_cases error : n = 3
  · simp [translateStatus, error]
  · simp [translateStatus, error, (not_congr cmp).mpr error]

private theorem status_fits (key : AES128Key) (iv : GcmIv) (sealed associated : ByteList) (cap : Nat) :
    (gcmAD key iv sealed associated cap).1 < 2 ^ 64 := by
  unfold gcmAD
  split
  · decide
  · split
    · decide
    · dsimp only
      split
      · exact (show 0 < 2 ^ 64 by decide)
      · exact (show 3 < 2 ^ 64 by decide)

private theorem outside_of_run {base copy gcm : Val} {wc wg : UInt32} {a : Authority}
    {s out : Cpu} {events : List Event} {packet header key cap}
    (h : Entry base copy gcm wc wg a s packet header key cap)
    (ran : LinkedReplay (fullFamily base copy gcm wc wg) a s events out) :
    ∀ p, ¬(wrapperStack s).Contains p → ¬(messageBuffer s cap).Contains p →
      out.mem.read p = s.mem.read p :=
  fun p stack msg => ran.keeps_unwritable p (fun wr =>
    (h.scopeRights.write p wr).elim stack msg)

private theorem caller_word {base copy gcm : Val} {wc wg : UInt32} {a : Authority}
    {s out : Cpu} {events : List Event} {packet header key cap}
    (h : Entry base copy gcm wc wg a s packet header key cap)
    (ran : LinkedReplay (fullFamily base copy gcm wc wg) a s events out) :
    out.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  have preserved := span_read64 (m := out.mem) (n := s.mem) (r := callerReturn s) (off := 0)
    (show 8 ≤ 8 by decide) h.returnAccess.valid
    (fun p hit => ran.keeps_unwritable p (h.shared_readonly (Or.inr (Or.inr (Or.inr (Or.inl hit))))))
  simpa only [callerReturn, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using preserved

theorem wrap_run {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s out : Cpu} {events}
    (run : LinkedReplay (wrapperFamily base wc wg) a s events out) :
    LinkedReplay (fullFamily base copy gcm wc wg) a s events out :=
  lift_wrapper_and_open (lift_wrapper run)

set_option maxRecDepth 10000
set_option maxHeartbeats 6500000

theorem finish_short {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s guarded : Cpu}
    {packet header key cap} (h : Entry base copy gcm wc wg a s packet header key cap)
    {initialEvents : List Event}
    (prefixRun : LinkedReplay (wrapperFamily base wc wg) a s initialEvents guarded)
    (guard : AfterGuard s guarded base packet header) (short : (sealed packet.bytes header).size < 17) :
    ∃ events out, LinkedReplay (fullFamily base copy gcm wc wg) a s events out ∧
      NativeResult s out cap (sealed packet.bytes header).size (openMessage packet.bytes header key cap) ∧
      events = initialEvents ++ [(base + 138#64, rejected, [])] ++ restoreTrace (base + 143#64) (privateStack s) := by
  let accepted := step rejected guarded
  have atReject : guarded.rip = base + 138#64 := by simpa only [if_pos short] using guard.pc
  obtain ⟨rejectEvents, reject⟩ := rejected_path h.codeRights atReject guard.live
  have init := prefixRun.append (reject.replay h.codeRights
    (prefixRun.keeps_code h.codeRights (wrapper_loaded h.nativeLoaded)))
  have state : accepted = _ := step_rejected guarded guard.live
  have release : accepted.rip = base + 143#64 := by rw [state, atReject, BitVec.add_assoc]; rfl
  have live : accepted.ms = none := by rw [state]; exact guard.live
  have sp : accepted.regs.get .rsp = privateStack s := by
    rw [state]
    exact guard.stack
  have memory : accepted.mem = pushSaves s := by rw [state]; exact guard.mem
  obtain ⟨tailEvents, out, tail, returns, mem, status, tailTrace⟩ :=
    restore_abi h release live sp (fun p _ => congrArg (·.read p) memory) (caller_word h (wrap_run init))
      (init.keeps_code h.codeRights (wrapper_loaded h.nativeLoaded))
  let ran := wrap_run (copy := copy) (gcm := gcm) (init.append tail)
  rw [openMessage_short key cap short]
  refine ⟨_, out, ran, ⟨returns, ran.keeps_platform, ?_, ?_, ?_, outside_of_run h ran⟩, ?_⟩
  · rw [status, state]
    rfl
  · simp
  · intro p inside _
    rw [mem, memory]
    exact pushSaves_outside h.stackAccess.valid (fun hit => h.stackMessage p
      ⟨regionSlice_inside _ 2864 48 h.stackAccess.valid (show 2912 ≤ 2912 by decide) p hit, inside⟩)
  · have rejectTrace : rejectEvents = [(base + 138#64, rejected, [])] := by
      rw [reject.trace]
      simp [linearTrace, atReject]
      rfl
    change initialEvents ++ rejectEvents ++ tailEvents = _
    rw [rejectTrace, tailTrace]

theorem finish_open_after {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s cpu : Cpu}
    {packet header key cap} (h : Entry base copy gcm wc wg a s packet header key cap)
    (enough : 17 ≤ (sealed packet.bytes header).size)
    {before : List Event} (previous : LinkedReplay (fullFamily base copy gcm wc wg) a s before cpu)
    (prepared : OpenPrepared s cpu base gcm packet header)
    (entry : OpenEntry gcm cpu packet.bytes header key cap)
    {returned : Cpu} {childEvents : List Event}
    (childRun : LinkedReplay (family base gcm wc wg) a cpu childEvents returned)
    (result : Crypto.AES128GCMAD.X86_64.Result entry.invocation returned)
    (childFrame : ∀ p, ¬entry.invocation.scope.exclusive p → returned.mem.read p = cpu.mem.read p) :
    ∃ events out, LinkedReplay (fullFamily base copy gcm wc wg) a s events out ∧
      NativeResult s out cap (sealed packet.bytes header).size (openMessage packet.bytes header key cap) ∧
      events = before ++ childEvents ++
        ([(base + 132#64, compareStatus, []), (base + 136#64, acceptedBranch, [])] ++
          (if returned.regs.get .rax = 3#64 then [(base + 138#64, rejected, [])] else [])) ++
        restoreTrace (base + 143#64) (privateStack s) := by
  have throughChild := previous.append (lift_wrapper_and_open (copyBase := copy) childRun)
  have childPC : returned.rip = base + 132#64 := by
    have ret := result.returns
    rw [entry.stateAgreement] at ret
    exact ret.trans prepared.link
  have childSP : returned.regs.get .rsp = privateStack s := by
    have sp := result.stack
    rw [entry.stateAgreement, prepared.stack, child_return_address, BitVec.sub_add_cancel] at sp
    exact sp
  have mainStack : Crypto.AES128GCMAE.X86_64.callStack entry.invocation.cpu = nested s := by
    rw [entry.stateAgreement]
    unfold Crypto.AES128GCMAE.X86_64.callStack nested
    rw [prepared.stack]
    change (⟨(wrapperStack s).base + 1536#64 - 1536#64, 1536⟩ : Region) =
      ⟨(wrapperStack s).base + 0#64, 1536⟩
    rw [BitVec.add_sub_cancel, BitVec.add_zero]
  have output : Crypto.AES128GCMAE.X86_64.outputBuffer entry.invocation.cpu entry.invocation.outputExtent =
      messageBuffer s cap := by
    rw [entry.stateAgreement, entry.extentAgreement]
    unfold Crypto.AES128GCMAE.X86_64.outputBuffer messageBuffer
    rw [show cpu.regs.get .r8 = s.regs.rcx from prepared.outputArg]
  have kept (p : Val) (inside : (saves s).Contains p) :
      returned.mem.read p = (pushSaves s).read p := by
    have outsideStaging : ¬(staging s).Contains p := fun hit =>
      regionSlices_disjoint (wrapperStack s) 1536 1312 2864 48 h.stackAccess.valid
        (show 2848 ≤ 2864 by decide) (show 2912 ≤ 2912 by decide) p ⟨hit, inside⟩
    refine (childFrame p ?_).trans (prepared.frame p outsideStaging)
    intro owns
    change (Crypto.AES128GCMAE.X86_64.callStack entry.invocation.cpu).Contains p ∨
      (Crypto.AES128GCMAE.X86_64.outputBuffer entry.invocation.cpu entry.invocation.outputExtent).Contains p at owns
    rw [mainStack, output] at owns
    rcases owns with stk | msg
    · exact regionSlices_disjoint (wrapperStack s) 0 1536 2864 48 h.stackAccess.valid
        (show 1536 ≤ 2864 by decide) (show 2912 ≤ 2912 by decide) p ⟨stk, inside⟩
    · exact h.stackMessage p
        ⟨regionSlice_inside _ 2864 48 h.stackAccess.valid (show 2912 ≤ 2912 by decide) p inside, msg⟩
  have startTail : canonical (returned.rip + 11#64) = true := by
    rw [childPC, BitVec.add_assoc]
    exact (h.codeRights.code 143 (by rw [chunks_length]; decide)).1
  obtain ⟨remapEvents, translation, remapShape⟩ := redirect_path h.codeRights childPC result.live
  have redirect := redirected_result returned result.live startTail
  have remap := translation.replay h.codeRights
    (throughChild.keeps_code h.codeRights (wrapper_loaded h.nativeLoaded))
  have completePrefix := throughChild.append (wrap_run (copy := copy) (gcm := gcm) remap)
  obtain ⟨tailEvents, out, last, returns, mem, status, tailTrace⟩ :=
    restore_abi h (redirect.1.trans (by rw [childPC, BitVec.add_assoc]; rfl)) redirect.2.1
      (redirect.2.2.2.1.trans childSP) (fun p hit => by rw [redirect.2.2.1]; exact kept p hit)
      (caller_word h completePrefix) (completePrefix.keeps_code h.codeRights (wrapper_loaded h.nativeLoaded))
  have ran := completePrefix.append (wrap_run (copy := copy) (gcm := gcm) last)
  have ref := openMessage_callee key cap (h.matching.valid_sealed_guard enough)
  have refExact : openMessage packet.bytes header key cap = translateStatus entry.invocation.reference :=
    ref.trans (congrArg translateStatus entry.reference.symm)
  have childStatusFits : entry.invocation.reference.1 < 2^64 := by
    rw [entry.reference]
    exact status_fits _ _ _ _ _
  rw [refExact]
  refine ⟨_, out, ran, ⟨returns, ran.keeps_platform, ?_, ?_, ?_, outside_of_run h ran⟩, ?_⟩
  · rw [status, redirect.2.2.2.2, result.status]
    exact translated_register childStatusFits _
  · intro value present
    rw [translated_output] at present
    obtain ⟨form, size, bytes⟩ := result.output value present
    refine ⟨form, ?_, ?_⟩
    · exact entry.extentAgreement ▸ size
    · rw [mem, redirect.2.2.1]
      rwa [output] at bytes
  · intro p inside unchanged
    have notStack : ¬(wrapperStack s).Contains p := fun hit => h.stackMessage p ⟨hit, inside⟩
    have initial : cpu.mem.read p = s.mem.read p :=
      (prepared.frame p (fun hit => notStack (regionSlice_inside _ 1536 1312 h.stackAccess.valid
        (show 2848 ≤ 2912 by decide) p hit))).trans
      (pushSaves_outside h.stackAccess.valid (fun hit => notStack (regionSlice_inside _ 2864 48 h.stackAccess.valid
        (show 2912 ≤ 2912 by decide) p hit)))
    have noNested : ¬(Crypto.AES128GCMAE.X86_64.callStack entry.invocation.cpu).Contains p := by
      rw [mainStack]
      exact fun hit => notStack (regionSlice_inside _ 0 1536 h.stackAccess.valid
        (show 1536 ≤ 2912 by decide) p hit)
    have inScope : entry.invocation.scope.protected p :=
      Or.inr (Or.inr (output.symm ▸ inside))
    have unmodified : ¬entry.invocation.written.Contains p := by
      unfold Invocation.written outputWrites at *
      rw [output, entry.sealedAgreement]
      by_cases success : entry.invocation.reference.1 = 0
      · rw [if_pos success]
        rw [if_pos ((translateStatus_success _).mpr success)] at unchanged
        exact unchanged
      · rw [if_neg success]
        rw [if_neg (fun ok => success ((translateStatus_success _).mp ok))] at unchanged
        exact unchanged
    have frame := result.frame p inScope noNested unmodified
    rw [entry.stateAgreement] at frame
    rw [mem, redirect.2.2.1, frame, initial]

  · change before ++ childEvents ++ remapEvents ++ tailEvents = _
    rw [remapShape, tailTrace]

theorem finish_open {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s cpu : Cpu}
    {packet header key cap} (h : Entry base copy gcm wc wg a s packet header key cap)
    (enough : 17 ≤ (sealed packet.bytes header).size)
    {before : List Event} (previous : LinkedReplay (fullFamily base copy gcm wc wg) a s before cpu)
    (prepared : OpenPrepared s cpu base gcm packet header) :
    ∃ events out, LinkedReplay (fullFamily base copy gcm wc wg) a s events out ∧
      NativeResult s out cap (sealed packet.bytes header).size (openMessage packet.bytes header key cap) := by
  obtain ⟨entry, masked⟩ := open_entry h previous prepared
  obtain ⟨_, _, childRun, _, result, childFrame⟩ :=
    open_native_parent (base := base) (copyWord := wc) (gcmWord := wg) entry masked
  obtain ⟨events, out, run, results, _⟩ := finish_open_after h enough previous prepared entry childRun result childFrame
  exact ⟨events, out, run, results⟩

def openBudget (packet : ByteArray) (hdr : Header) : Nat :=
  let count := (sealed packet hdr).size
  let payload := count - 16
  49 + count + (51 + Crypto.AES128GCMAD.X86_64.setupBudget +
    (28 + (AES128GHASH.X86_64.callCode hdr.associated.size).length +
      (AES128GHASH.X86_64.callCode payload).length +
      (AES128GHASH.X86_64.callCode 16).length) +
    Crypto.AES128GCMAD.X86_64.ctrBudget payload)

theorem open_budget {gcm : Val} {cpu : Cpu} {packet : ByteArray} {header : Header} {key : AES128Key} {cap : Nat}
    (entry : OpenEntry gcm cpu packet header key cap) :
    openBudget packet header = 49 + (sealed packet header).size + Crypto.AES128GCMAD.X86_64.budget entry.invocation := by
  unfold openBudget Crypto.AES128GCMAD.X86_64.budget Crypto.AES128GCMAD.X86_64.authBudget
  rw [entry.sealedAgreement, entry.associatedAgreement]
  rfl

theorem native_serial {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s : Cpu}
    {packet header key cap} (h : Entry base copy gcm wc wg a s packet header key cap) :
    ∃ events out, LinkedReplay (fullFamily base copy gcm wc wg) a s events out ∧
      NativeResult s out cap (sealed packet.bytes header).size (openMessage packet.bytes header key cap) ∧
      events.length ≤ openBudget packet.bytes header := by
  obtain ⟨prefixEvents, prefixRun, guard, prefixShape, _⟩ := replay_prefix h
  have prefixLength : prefixEvents.length ≤ 19 := by
    rw [prefixShape, List.length_append, linearTrace_length, linearTrace_length]
    have guardLength (x : Cpu) : (guardInstructions x).length ≤ 6 := by
      dsimp only [guardInstructions]
      split <;> first | decide | (split <;> decide)
    have setupLength : prologue.length = 13 := rfl
    rw [setupLength]
    exact Nat.add_le_add_left (guardLength _) 13
  by_cases short : (sealed packet.bytes header).size < 17
  · obtain ⟨events, out, run, result, shape⟩ := finish_short h prefixRun guard short
    refine ⟨events, out, run, result, ?_⟩
    rw [shape, List.length_append, List.length_append]
    change prefixEvents.length + 1 + 8 ≤ _
    dsimp only [openBudget]
    omega
  · have enough := Nat.le_of_not_lt short
    obtain ⟨copyPrep, child, callCopy, copyReady, actual, shapeCopy⟩ := prepare_copy_call h prefixRun guard enough
    have main := prefixRun.append callCopy
    obtain ⟨ready, cpu, enterGCM, openReady, copyTrace, _, _, _, _, n, shapeReady⟩ :=
      prepare_gcm_call h main guard copyReady actual
    let runIn := (wrap_run (copy := copy) (gcm := gcm) main).append enterGCM
    obtain ⟨entry, masked⟩ := open_entry h runIn openReady
    obtain ⟨returned, childEvents, childRun, budget, result, childFrame⟩ :=
      open_native_parent (base := base) (copyWord := wc) (gcmWord := wg) entry masked
    obtain ⟨events, out, whole, final, trace⟩ :=
      finish_open_after h enough runIn openReady entry childRun result childFrame
    refine ⟨events, out, whole, final, ?_⟩
    have prepLength : copyPrep.length = 9 := by rw [shapeCopy]; rfl
    have openLength : ready.length = (sealed packet.bytes header).size + 10 := by
      rw [shapeReady, List.length_append, n]
      change (sealed packet.bytes header).size + 4 + 6 = _
      omega
    rw [trace, open_budget entry]
    simp only [List.length_append, prepLength, openLength, List.length_cons, List.length_nil]
    rw [show (restoreTrace (base + 143#64) (privateStack s)).length = 8 from rfl]
    by_cases error : returned.regs.get .rax = 3#64 <;> simp only [error, if_false, if_true,
      List.length_cons, List.length_nil] <;> omega

end Discv5.MessageDecrypt.X86_64
