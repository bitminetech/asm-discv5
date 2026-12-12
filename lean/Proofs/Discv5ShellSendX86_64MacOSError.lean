import Proofs.Discv5ShellSendX86_64MacOSNativeReturn

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_word_unchanged readN_bit read_written_byte)
open Discv5.ShellSockaddr.X86_64 (shift_span)

set_option maxRecDepth 5500
set_option maxHeartbeats 1600000

private theorem separate_thread_errno {api g table socket act s}
    (entry : ScopedEntry api g table socket act s) (r : Region)
    (own : r ∈ [Linux.frame s.regs.rsp, Linux.eventRegion s]) : r.Disjoint (errnoStorage api) := by
  obtain equal | equal : r = Linux.frame s.regs.rsp ∨ r = Linux.eventRegion s := by simpa using own
  · subst r
    exact (List.pairwise_cons.mp entry.writesPairwise).1 _ (by simp)
  · subst r
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp entry.writesPairwise).2).1 _ (by simp)

theorem failure_owned_memory {api g table socket act s v}
    (entry : ScopedEntry api g table socket act s) (code : UInt32)
    (r : Region) (own : r ∈ [Linux.frame s.regs.rsp, Linux.eventRegion s]) (a : Val) (inside : r.Contains a) :
    (api.sendReturn (.rejected code) v).mem.read a = v.mem.read a := by
  change ((v.mem.writeN api.legacyErrno (code.toBitVec.zeroExtend 64) 4).writeN
      api.threadErrno (code.toBitVec.zeroExtend 64) 4).read a = _
  rw [writeN_outside, writeN_outside]
  · intro i hi same
    have valid := entry.dataValid (legacyErrnoStorage api) (by simp [writableRegions])
    exact entry.legacyErrnoApart r own a inside (same ▸ offset_in valid hi)
  · intro i hi same
    have valid := entry.dataValid (errnoStorage api) (by simp [writableRegions])
    exact separate_thread_errno entry r own a inside (same ▸ offset_in valid hi)

theorem saved_and_event {api g table socket act s v w}
    (entry : ScopedEntry api g table socket act s)
    (equiv : ∀ r ∈ [Linux.frame s.regs.rsp, Linux.eventRegion s], ∀ a, r.Contains a →
      w.mem.read a = v.mem.read a)
    (saved : Linux.Saved s v) (event : Linux.encodeEvent s v {}) :
    Linux.Saved s w ∧ Linux.encodeEvent s w {} := by
  refine ⟨?_, ?_⟩
  · intro i hi
    refine Eq.trans ?_ (saved i hi)
    exact read_word_unchanged _ (fun j hj => equiv _ (by simp) _
      (spill_span entry (n := i+1) (by omega) (by omega) hj))
  · have span := entry.dataValid (Linux.eventRegion s) (by simp [writableRegions])
    have unchanged (off : Nat) (fit : off + 8 ≤ 24) :
        w.mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 off) =
          v.mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 off) :=
      read_word_unchanged _ (fun j hj => equiv _ (by simp) _ (shift_span span fit _ hj))
    have first := unchanged 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
    exact ⟨first.trans event.1, (unchanged 8 (by decide)).trans event.2.1, (unchanged 16 (by decide)).trans event.2.2⟩

private theorem readN_top_zero (m : Mem) (a : Val) (n i : Nat) (high : 8 * n ≤ i) :
    (m.readN a n).getLsbD i = false := by
  induction n generalizing a i with
  | zero => simp [Mem.readN]
  | succ n ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_of_ge (m.read a) i (by omega), Bool.and_false,
      ih _ _ (by omega), Bool.and_false, Bool.false_or]

theorem read_written_errno (m : Mem) (a : Val) (code : UInt32) :
    (m.writeSize .d a (code.toBitVec.zeroExtend 64)).readSize .d a = code.toBitVec.zeroExtend 64 := by
  let bits := code.toBitVec.zeroExtend 64
  change (m.writeN a bits 4).readN a 4 = bits
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases low : i < 32
  · have split : 8 * (i / 8) + i % 8 = i := by omega
    have fit : i / 8 < 4 := by omega
    calc
      _ = ((m.writeN a bits 4).readN a 4).getLsbD (8 * (i / 8) + i % 8) := by rw [split]
      _ = bits.getLsbD i := by
        rw [readN_bit _ _ 4 _ _ fit (by omega) (by omega),
          read_written_byte _ _ _ 4 _ fit (by decide), BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
        simp [show i % 8 < 8 by omega, split]
  · rw [readN_top_zero _ _ _ _ (by omega)]
    simp [bits, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge code.toBitVec i (by omega)]

theorem call_errno {api g table socket act s v} (entry : ScopedEntry api g table socket act s)
    (code : UInt32) (live : v.ms = none) (stable : Frame api s v) (pc : v.rip = s.rip + 122)
    (sp : v.regs.rsp = s.regs.rsp - 184) (pointer : v.regs.r12 = s.regs.rdx)
    (errnoValue : v.mem.readSize .d api.threadErrno = code.toBitVec.zeroExtend 64)
    (saved : Linux.Saved s v) (event : Linux.encodeEvent s v {}) :
    ∃ trace t, Replay api g table socket s.rip (continuation s) (.errorPending code)
      v trace [] .errorRead t ∧ trace.length = 2 ∧
      t.rip = s.rip + 128 ∧ t.ms = none ∧ Frame api s t ∧
      t.regs.rax = api.threadErrno ∧ t.regs.rsp = s.regs.rsp - 184 ∧ t.regs.r12 = s.regs.rdx ∧
      t.mem.readSize .d api.threadErrno = code.toBitVec.zeroExtend 64 ∧
      Linux.Saved s t ∧ Linux.encodeEvent s t {} ∧
      trace = [importObservation s .errno, .errno api.errno api.threadErrno (s.regs.rsp - 192)] := by
  have slotWithin (i : Nat) (hi : i < 8) :
      (Linux.frame s.regs.rsp).Contains (v.regs.rsp - 8 + BitVec.ofNat 64 i) := by
    rw [sp, BitVec.sub_sub]
    change (Linux.frame s.regs.rsp).Contains (s.regs.rsp - 192#64 + BitVec.ofNat 64 i)
    simpa only [BitVec.add_zero] using stack_span entry (n := 192) (off := 0) (i := i) (by decide) (by omega)
  obtain ⟨_, u, got, gotLen, atErrno, uLive, _, frame, uSp, ret, uMem, uR12, importObserved⟩ :=
    entry.reachesBoundImport .errno live stable pc slotWithin (.errorPending code) sp
  have exactSP : u.regs.rsp = s.regs.rsp - 192 := by
    rw [uSp, sp, BitVec.sub_sub]
    rfl
  have nativeSlot := native_return_slot entry (name := .errno) exactSP ret
  have away : u.rip ≠ continuation s := by
    change u.rip = api.errno at atErrno
    rw [atErrno]
    intro same
    have distinct := entry.distinctReturns
    simp [same] at distinct
  have errnoOK : u.mem.readSize .d api.threadErrno = code.toBitVec.zeroExtend 64 := by
    rw [← errnoValue]
    change u.mem.readN api.threadErrno 4 = v.mem.readN api.threadErrno 4
    apply Mem.readN_congr
    intro i hi
    rw [uMem, writeN_outside]
    intro j hj same
    exact separate_thread_errno entry (Linux.frame s.regs.rsp) (by simp) _
      (same ▸ slotWithin j hj) (offset_in (entry.dataValid (errnoStorage api) (by simp [writableRegions])) hi)
  have external : ErrnoTransition api g code u (api.errnoReturn u) :=
    .returns atErrno uLive nativeSlot errnoOK
  have edge : Edge api g table socket s.rip (continuation s) (.errorPending code) u
      [.errno u.rip api.threadErrno u.regs.rsp] [] .errorRead (api.errnoReturn u) := .errno away external
  have fits : (api.errnoReturn u).regs.rsp = s.regs.rsp - 184 := by
    change u.regs.rsp + 8 = _
    rw [exactSP, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨_, _, got.append (.extend edge (.empty _ _)), by simp [gotLen], ?_, uLive, frame, rfl,
    fits, uR12.trans pointer, errnoOK, ?_, ?_, ?_⟩
  · change u.mem.readSize .q u.regs.rsp = s.rip + 128
    simpa [returnPC, callOffset, BitVec.add_assoc] using ret
  · intro i hi
    refine Eq.trans ?_ (saved i hi)
    apply read_word_unchanged
    intro j hj
    change u.mem.read _ = _
    rw [uMem, writeN_outside]
    intro k hk same
    rw [sp, BitVec.sub_sub] at same
    change _ = s.regs.rsp - 192#64 + BitVec.ofNat 64 k at same
    exact Linux.slots_separate entry.stackRoom (x := i+1) (y := 24)
      (by omega) (by decide) (by omega) (by decide) (by omega) hj hk same
  · have equiv (off : Nat) (fit : off + 8 ≤ 24) :
        u.mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 off) =
          v.mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 off) := by
      apply read_word_unchanged
      intro i hi
      rw [uMem, writeN_outside]
      intro j hj same
      have inEvent := shift_span (entry.dataValid (Linux.eventRegion s) (by simp [writableRegions])) fit i hi
      exact stack_separate_event entry _ (same ▸ slotWithin j hj) inEvent
    have first := equiv 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
    exact ⟨first.trans event.1, (equiv 8 (by decide)).trans event.2.1, (equiv 16 (by decide)).trans event.2.2⟩
  · rw [importObserved, atErrno, exactSP]
    rfl

theorem load_errno_replay {api g table socket act s v}
    (entry : ScopedEntry api g table socket act s) (code : UInt32)
    (stable : Frame api s v) (live : v.ms = none) (pc : v.rip = s.rip + 128)
    (ptr : v.regs.rax = api.threadErrno)
    (value : v.mem.readSize .d api.threadErrno = code.toBitVec.zeroExtend 64) :
    let w := loadError v
    ∃ trace, Replay api g table socket s.rip (continuation s) .errorRead v trace [] .errorRead w ∧
      trace.length = 1 ∧ w.rip = s.rip + 131 ∧ w.regs.r13 = code.toBitVec.zeroExtend 64 ∧
      w.mem = v.mem ∧ w.ms = v.ms ∧ w.regs.rsp = v.regs.rsp ∧ w.regs.r12 = v.regs.r12 ∧ trace = [ordinaryAt s 128 3 (some (api.threadErrno, 4))] := by
  obtain ⟨err, next, mem⟩ := errno_load v live api.threadErrno code ptr value
  have nextPC : (loadError v).rip = s.rip + 131 := by
    rw [next, pc, BitVec.add_assoc]
    rfl
  have frameFacts : (loadError v).ms = v.ms ∧ (loadError v).regs.rsp = v.regs.rsp ∧
      (loadError v).regs.r12 = v.regs.r12 := by
    let u := step ⟨.mov .d (.reg .r13) (.mem {base := some .rax}), 3⟩ v
    change u.ms = v.ms ∧ u.regs.rsp = v.regs.rsp ∧ u.regs.r12 = v.regs.r12
    dsimp only [u]
    rw [step_mov_reg_mem .d .r13 _ live rfl]
    exact ⟨rfl, rfl, rfl⟩
  have read := entry.userStep (t := v) (u := loadError v) stable (.wrapper ⟨33, by decide⟩)
    pc live rfl .errorRead
  refine ⟨_, .extend read (.empty _ _), rfl, nextPC, err, mem, frameFacts.1, frameFacts.2.1, frameFacts.2.2, ?_⟩
  let ea : Ea := {base := some .rax}
  have address : ea.addr v (v.rip + 3#64) = api.threadErrno := by
    simp [ea, Ea.addr, Ea.offset, Regs.get, ptr]
  change [Observation.ordinary ⟨v.rip, 3, some (ea.addr v (v.rip + 3#64), 4), none⟩] = _
  rw [address, pc]
  rfl

def errnoTrace (api : APIs) (s : Cpu) : List Observation :=
  [importObservation s .errno, .errno api.errno api.threadErrno (s.regs.rsp - 192),
    ordinaryAt s 128 3 (some (api.threadErrno, 4))]

theorem fails_to_return {api g table socket s endpoint payload}
    (entry : ScopedEntry api g table socket (.send endpoint payload) s)
    (nonempty : (datagramLayout socket endpoint).length ≠ 0) (code : UInt32)
    (codeOK : 0 < code.toNat ∧ code.toNat < 2^31) :
    let request : Request := ⟨socket.descriptor, socket.identity,
      (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte, payload⟩
    ∃ trace t, Finished api g table socket s t trace [(request, .rejected code)] ∧ trace.length ≤ 73 ∧
      Returned api s t ∧ Linux.encodeEvent s t {error := UInt64.ofNat code.toNat} ∧
      trace = observedSend api s socket endpoint payload.length ++ replyTestTrace s ++
        errnoTrace api s ++ storeTrace s ++ returnTailTrace s := by
  obtain ⟨_, native, before, len, atSend, live, sp, ret, args, stable, requested, saved, event, eventPtr, callsObserved, argsObserved⟩ :=
    native_reachable entry nonempty
  have desc : (asRequest native socket).descriptor = socket.descriptor := by rw [requested]
  have send := send_reply_reached entry (.rejected code) live atSend sp ret args desc codeOK
  let after := api.sendReturn (.rejected code) native
  have afterFrame : Frame api s after := send_reply_frame entry stable _
  have testPC : after.rip = s.rip + 117 := ret
  have sign : after.regs.rax.msb = true := by
    change (-1#64).msb = true
    decide
  obtain ⟨_, branch, branchLen, branchObserved⟩ := reply_replay entry (.errorPending code) afterFrame live testPC
  have pc : (branchReply after).rip = s.rip + 122 := by
    change after.rip + (if after.regs.rax.msb then 5 else 19) = _
    rw [testPC, sign]
    change s.rip + 117#64 + 5#64 = s.rip + 122#64
    rw [BitVec.add_assoc]
    rfl
  have currentError : after.mem.readSize .d api.threadErrno = code.toBitVec.zeroExtend 64 :=
    read_written_errno _ _ _
  have memFrame : ∀ r ∈ [Linux.frame s.regs.rsp, Linux.eventRegion s], ∀ a,
      r.Contains a → (branchReply after).mem.read a = native.mem.read a :=
    failure_owned_memory entry code
  obtain ⟨savedAfter, eventAfter⟩ :=
    saved_and_event (w := branchReply after) entry memFrame saved event
  obtain ⟨_, errno, invokeErrno, errnoLen, errnoPC, errnoLive, afterErrnoFrame, ptr,
    errnoSP, eventAddress, lookup, errnoSaved, errnoEvent, errnoObserved⟩ :=
    call_errno (v := branchReply after) entry code live afterFrame pc (native_sp_back sp) eventPtr
      currentError savedAfter eventAfter
  obtain ⟨_, load, loadLen, loadPC, value, mem, loadLive, loadSP, loadPtr, loadObserved⟩ :=
    load_errno_replay entry code afterErrnoFrame errnoLive errnoPC ptr lookup
  have loadedFrame : Frame api s (loadError errno) := by
    intro a outside
    rw [mem]
    exact afterErrnoFrame a outside
  have loadedSaved : Linux.Saved s (loadError errno) := by
    intro i hi
    rw [mem]
    exact errnoSaved i hi
  have loadedEvent : Linux.encodeEvent s (loadError errno) {} := Linux.event_copy {} mem errnoEvent
  obtain ⟨_, t, finish, finishLen, abi, published, finishObserved⟩ := rejects_to_return entry .errorRead
    (loadLive.trans errnoLive) loadedFrame loadedSaved loadedEvent loadPC
      (loadSP.trans errnoSP) (loadPtr.trans eventAddress)
  have history := before.append (.extend send (branch.append (invokeErrno.append (load.append finish))))
  rw [requested] at history
  have codeWord : UInt64.ofBitVec (loadError errno).regs.r13 = UInt64.ofNat code.toNat := by
    rw [value]
    apply UInt64.toNat_inj.mp
    change (code.toBitVec.setWidth 64).toNat = (BitVec.ofNat 64 code.toNat).toNat
    rw [BitVec.toNat_setWidth_of_le (by decide), UInt32.toNat_toBitVec, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [codeWord] at published
  refine ⟨_, t, ⟨.errorRead, history, abi.pc⟩, ?_, abi, published, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [observedSend, callsObserved, argsObserved, atSend, sp, branchObserved, errnoObserved,
      loadObserved, finishObserved, errnoTrace, List.append_assoc, List.cons_append, List.nil_append]

end Discv5.ShellSend.X86_64.MacOS
