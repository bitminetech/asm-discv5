import Proofs.Discv5ShellSendX86_64MacOSDatagram
import Proofs.Discv5ShellSendX86_64MacOSArgs

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellSockaddr (UDPEndpoint sockaddr)
open Discv5.ShellSockaddr.X86_64 (shift_span)
open Discv5.ShellSend.X86_64.Linux (frame actionRegion context sockaddrAddress)

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def argumentSite (n : Nat) (fit : n < 6) : Site :=
  .wrapper ⟨23 + n, by change 23 + n < 44; omega⟩

def argPC (base : Val) (n : Nat) : Val :=
  base + BitVec.ofNat 64 eagerOffsets[23 + n]!

theorem argument_instruction (i : Fin 6) : (argumentSite i i.isLt).instruction =
      ([⟨.mov .d (.reg .r9) (.reg .rax), 3⟩,
        ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx}), 3⟩,
        ⟨.lea .q .rsi {base := some .rbp, disp := 56}, 4⟩,
        ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 48}), 4⟩,
        ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩,
        ⟨.mov .q (.reg .r8) (.reg .rsp), 3⟩] : List Instr)[i.val]! := by revert i; decide +kernel

theorem argument_step {base : Val} (s : Cpu) (live : s.ms = none) (n : Nat) (fit : n < 6)
    (pc : s.rip = argPC base n) :
    let t := step (argumentSite n fit).instruction s
    t.ms = none ∧ t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧ t.rip = argPC base (n + 1) ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp := by
  have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rw [argument_instruction ⟨n, fit⟩]
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [argPC, eagerOffsets, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.setRip,
      Cpu.setReg, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.undefBit,
      Oracle.draw, Regs.set, Ea.addr, Ea.offset, pc, BitVec.add_assoc]

theorem argument_access {initial s : Cpu} (n : Nat) (fit : n < 6)
    (pc : s.rip = argPC initial.rip n)
    (context : s.regs.rbx = initial.regs.rdi) (action : s.regs.rbp = initial.regs.rsi) :
    Observation.ordinary (observe s (argumentSite n fit).instruction) =
      argumentObservation initial n := by
  have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rw [argument_instruction ⟨n, fit⟩]
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [observe, argumentObservation, ordinaryAt, argPC, eagerOffsets, pc, context, action,
      Ea.addr, Ea.offset, Regs.get, BitVec.add_assoc]

/-- Symbolic execution of each of the six argument instructions, in order. -/
def argPrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => if h : n < 6 then step (argumentSite n h).instruction (argPrefix s n)
    else argPrefix s n

theorem argPrefix_complete (s : Cpu) : argPrefix s 6 = argumentSetup s := rfl

theorem argue {api g table socket act initial s}
    (entry : ScopedEntry api g table socket act initial)
    (live : s.ms = none) (stable : Frame api initial s)
    (pc : s.rip = initial.rip + 92)
    (context : s.regs.rbx = initial.regs.rdi) (action : s.regs.rbp = initial.regs.rsi) (n : Nat) (fit : n ≤ 6) :
    ∃ trace, Replay api g table socket initial.rip (continuation initial)
      .idle s trace [] .idle (argPrefix s n) ∧ trace.length = n ∧
      (argPrefix s n).ms = none ∧ (argPrefix s n).mem = s.mem ∧
      (argPrefix s n).regs.rsp = s.regs.rsp ∧ (argPrefix s n).rip = argPC initial.rip n ∧
      (argPrefix s n).regs.rbx = initial.regs.rdi ∧ (argPrefix s n).regs.rbp = initial.regs.rsi ∧
      trace = argumentPrefixTrace initial n := by
  induction n with
  | zero => exact ⟨[], .empty _ _, rfl, live, rfl, rfl, pc, context, action, rfl⟩
  | succ n ih =>
    have usable : n < 6 := by omega
    obtain ⟨trace, pre, length, oldLive, oldMem, oldSP, oldPC, oldContext, oldAction, observed⟩ := ih (by omega)
    have facts := argument_step (argPrefix s n) oldLive n usable oldPC
    have stableArg : Frame api initial (argPrefix s n) := by
      intro a outside
      rw [oldMem]
      exact stable a outside
    have atPC : (argPrefix s n).rip = (argumentSite n usable).address initial.rip := oldPC
    have stepEq : step (argumentSite n usable).instruction (argPrefix s n) = argPrefix s (n + 1) := by
      simp [argPrefix, usable]
    have edge := entry.userStep stableArg (argumentSite n usable) atPC oldLive stepEq .idle
    rw [stepEq] at facts
    refine ⟨_, pre.append (.extend edge (.empty _ _)), ?_, facts.1,
      facts.2.1.trans oldMem, facts.2.2.1.trans oldSP, facts.2.2.2.1, facts.2.2.2.2.1.trans oldContext,
      facts.2.2.2.2.2.trans oldAction, ?_⟩
    · simp [length]
    · rw [observed, argumentPrefixTrace]
      exact congrArg (fun o => argumentPrefixTrace initial n ++ [o])
        (argument_access n usable oldPC oldContext oldAction)

theorem setup_arguments {api g table socket act initial s}
    (entry : ScopedEntry api g table socket act initial)
    (live : s.ms = none) (stable : Frame api initial s) (pc : s.rip = initial.rip + 92)
    (context : s.regs.rbx = initial.regs.rdi) (action : s.regs.rbp = initial.regs.rsi) :
    ∃ trace, Replay api g table socket initial.rip (continuation initial)
      .idle s trace [] .idle (argumentSetup s) ∧ trace.length = 6 ∧
      (argumentSetup s).ms = none ∧ (argumentSetup s).mem = s.mem ∧
      (argumentSetup s).regs.rsp = s.regs.rsp ∧ (argumentSetup s).rip = initial.rip + 111 ∧ trace = argumentTrace initial := by
  obtain ⟨trace, replay, length, live, same, sp, target, _, _, observed⟩ := argue entry live stable pc context action 6 (by decide)
  rw [argPrefix_complete] at replay live same sp target
  exact ⟨trace, replay, length, live, same, sp, target, observed⟩

theorem route_nonzero {socket : Socket} {endpoint : UDPEndpoint}
    (nonempty : (datagramLayout socket endpoint).length ≠ 0) :
    BitVec.ofNat 64 (datagramLayout socket endpoint).length ≠ 0 := by
  intro zero
  have cases := sockaddr_length_cases socket endpoint
  rcases cases with h | h | h
  · exact nonempty h
  · rw [h] at zero
    exact (by decide : (16#64) ≠ 0) zero
  · rw [h] at zero
    exact (by decide : (28#64) ≠ 0) zero

theorem native_argument_values {api g table socket endpoint payload initial w}
    (entry : ScopedEntry api g table socket (.send endpoint payload) initial)
    (p : Prepared api initial w) (length : w.regs.rax = BitVec.ofNat 64 (datagramLayout socket endpoint).length) :
    arguments (argumentSetup w) =
      ⟨socket.descriptor.toBitVec.truncate 32, initial.regs.rsi + 56,
        BitVec.ofNat 64 payload.length, 0, sockaddrAddress initial,
        BitVec.ofNat 32 (datagramLayout socket endpoint).length⟩ := by
  have values := (argumentSetup_effect w p.live).1
  have fd := context_word entry p.frame 0 (by decide)
  change w.mem.readSize .q (initial.regs.rdi + 0#64) =
    initial.mem.readSize .q (initial.regs.rdi + 0#64) at fd
  rw [BitVec.add_zero] at fd
  have len := action_word entry p.frame 48 (by change 56 ≤ 56 + payload.length; omega)
  change w.mem.readSize .q (initial.regs.rsi + 48) = initial.mem.readSize .q (initial.regs.rsi + 48) at len
  rw [values, p.context, p.action, p.stack, fd, len, entry.socketEncoded.1,
    entry.actionEncoded.2.2.1, length]
  simp

theorem native_argument_permissions {api g table socket endpoint payload initial w}
    (entry : ScopedEntry api g table socket (.send endpoint payload) initial)
    (args : arguments w =
      ⟨socket.descriptor.toBitVec.truncate 32, initial.regs.rsi + 56,
        BitVec.ofNat 64 payload.length, 0, sockaddrAddress initial,
        BitVec.ofNat 32 (datagramLayout socket endpoint).length⟩) :
    (arguments w).Permitted g := by
  rw [args]
  have psize : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    have bound := entry.checkedAction.2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have dsize : (BitVec.ofNat 32 (datagramLayout socket endpoint).length).toNat =
      (datagramLayout socket endpoint).length := by
    have bound := sockaddr_length_cases socket endpoint
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨rfl, ?_, ?_⟩
  · intro i byte
    change i < (BitVec.ofNat 64 payload.length).toNat at byte
    rw [psize] at byte
    have valid : (actionRegion initial (.send endpoint payload)).Valid :=
      entry.dataValid _ (by simp [inputRegions])
    exact entry.readGrant _ (by simp [inputRegions]) _
      (shift_span valid (off := 56) (width := payload.length) (Nat.le_refl _) i byte)
  · intro i byte
    change i < (BitVec.ofNat 32 (datagramLayout socket endpoint).length).toNat at byte
    rw [dsize] at byte
    have bound := sockaddr_length_cases socket endpoint
    have span := stack_span entry (n := 184) (off := 0) (i := i) (by decide) (by omega)
    exact entry.readGrant (frame initial.regs.rsp) (by simp) _
      (by simpa only [BitVec.add_zero] using span)

theorem exact_request {api g table socket endpoint payload initial t}
    (entry : ScopedEntry api g table socket (.send endpoint payload) initial)
    (stable : Frame api initial t)
    (args : arguments t =
      ⟨socket.descriptor.toBitVec.truncate 32, initial.regs.rsi + 56,
        BitVec.ofNat 64 payload.length, 0, sockaddrAddress initial,
        BitVec.ofNat 32 (datagramLayout socket endpoint).length⟩)
    (destination : ∀ i < 32, t.mem.read (sockaddrAddress initial + BitVec.ofNat 64 i) =
      ((datagramLayout socket endpoint).byte i).toBitVec) :
    asRequest t socket = ⟨socket.descriptor, socket.identity,
      (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte,
      payload⟩ := by
  have count : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    have bound := entry.checkedAction.2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have destCount : (BitVec.ofNat 32 (datagramLayout socket endpoint).length).toNat =
      (datagramLayout socket endpoint).length := by
    have bound := sockaddr_length_cases socket endpoint
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have dword : UInt64.ofBitVec ((socket.descriptor.toBitVec.truncate 32).zeroExtend 64) =
      socket.descriptor := by
    apply UInt64.toNat_inj.mp
    have bound := entry.descriptorWidth
    rw [UInt64.toNat_ofBitVec]
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, UInt64.toNat_toBitVec]
    rw [Nat.mod_eq_of_lt (by omega : socket.descriptor.toNat < 2^32),
      Nat.mod_eq_of_lt (by omega : socket.descriptor.toNat < 2^64)]
  have exactDestination : readBytes t.mem (sockaddrAddress initial) (datagramLayout socket endpoint).length =
      (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte := by
    unfold readBytes
    apply List.map_congr_left
    intro i hi
    have iBound := List.mem_range.mp hi
    have len := sockaddr_length_cases socket endpoint
    rw [destination i (by omega)]
  have exactPayload : readBytes t.mem (initial.regs.rsi + 56) payload.length = payload := by
    refine Eq.trans ?_ entry.actionEncoded.2.2.2
    unfold readBytes Discv5.ShellSend.X86_64.Linux.readBytes
    apply List.map_congr_left
    intro i hi
    have valid : (actionRegion initial (.send endpoint payload)).Valid :=
      entry.dataValid _ (by simp [inputRegions])
    have inside := shift_span valid (off := 56) (width := payload.length) (Nat.le_refl _) i (List.mem_range.mp hi)
    exact congrArg UInt8.ofBitVec (stable _ (entry.stable _ (by simp [inputRegions]) _ inside))
  simp only [asRequest, args, count, destCount, dword, exactDestination]
  exact congrArg (fun bytes => Request.mk socket.descriptor socket.identity _ bytes) exactPayload

def destinationTrace (s : Cpu) : List Observation :=
  headTrace s ++ dispatchTrace s ++ childSetupTrace s ++
    (Discv5.ShellSockaddr.X86_64.nativeTrace .macos (childEntry s)).map Observation.child ++
    routeTrace s

def sendPrefixTrace (s : Cpu) : List Observation :=
  destinationTrace s ++ argumentTrace s ++ [importObservation s .sendto]

def issuedArguments (s : Cpu) (socket : Socket) (endpoint : UDPEndpoint)
    (payloadLength : Nat) : SendArguments :=
  ⟨socket.descriptor.toBitVec.truncate 32, s.regs.rsi + 56, BitVec.ofNat 64 payloadLength, 0,
    sockaddrAddress s, BitVec.ofNat 32 (datagramLayout socket endpoint).length⟩

theorem native_reachable {api g table socket endpoint payload initial}
    (entry : ScopedEntry api g table socket (.send endpoint payload) initial)
    (nonempty : (datagramLayout socket endpoint).length ≠ 0) :
    ∃ trace t, Replay api g table socket initial.rip (continuation initial)
      .idle initial trace [] .idle t ∧ trace.length ≤ 57 ∧ t.rip = api.sendto ∧
      t.ms = none ∧ t.regs.rsp = initial.regs.rsp - 192 ∧
      t.mem.readSize .q t.regs.rsp = initial.rip + 117 ∧
      (arguments t).Permitted g ∧ Frame api initial t ∧
      asRequest t socket = ⟨socket.descriptor, socket.identity,
        (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte,
        payload⟩ ∧ Linux.Saved initial t ∧ Linux.encodeEvent initial t {} ∧
        t.regs.r12 = initial.regs.rdx ∧ trace = sendPrefixTrace initial ∧
        arguments t = issuedArguments initial socket endpoint payload.length := by
  obtain ⟨_, start, startLen, startTrace⟩ := preamble entry
  obtain ⟨_, kind, kindLen, kindTrace⟩ := dispatch entry
  obtain ⟨_, call, callLen, callTrace⟩ := walkToChild entry
  obtain ⟨child, _, childRun, childLen, prepared, atChildReturn, layout, bytes, childSaved, childEvent, childTrace⟩ := child_outcome entry
  obtain ⟨_, family, familyLen, familyTrace⟩ := destination_step entry prepared atChildReturn
  let w := routeDestination child
  have wPrep : Prepared api initial w :=
    ⟨prepared.live, prepared.frame, prepared.stack, prepared.context, prepared.action, prepared.event⟩
  have atArgs : w.rip = initial.rip + 92 := by
    have value : child.regs.rax ≠ 0 := layout ▸ route_nonzero nonempty
    change (routeDestination child).rip = _
    have nz : child.regs.rax ≠ 0#64 := value
    simp [routeDestination, testDestination, setFamilyError, Cpu.setRip, nz, atChildReturn,
      BitVec.add_assoc]
  obtain ⟨_, argRun, argLen, argLive, argMem, argSP, atSendCall, argTrace⟩ :=
    setup_arguments entry wPrep.live wPrep.frame atArgs wPrep.context wPrep.action
  have argsFrame : Frame api initial (argumentSetup w) := by
    intro a outside
    rw [argMem]
    exact wPrep.frame _ outside
  have frameSlot (i : Nat) (fit : i < 8) :
      (frame initial.regs.rsp).Contains ((argumentSetup w).regs.rsp - 8 + BitVec.ofNat 64 i) := by
    rw [argSP, wPrep.stack]
    change (frame initial.regs.rsp).Contains (initial.regs.rsp - 184#64 - 8#64 + BitVec.ofNat 64 i)
    have span := stack_span entry (n := 192) (off := 0) (i := i) (by decide) (by omega)
    simpa only [BitVec.sub_sub, BitVec.add_zero] using span
  obtain ⟨_, t, imports, importsLen, atAPI, live, sameArgs, stable, sp, callRet, callMemory, afterR12, importTrace⟩ :=
    entry.reachesBoundImport .sendto argLive argsFrame atSendCall frameSlot .idle (argSP.trans wPrep.stack)
  have combined := start.append (kind.append (call.append
    ((Replay.extend childRun (.empty _ _)).append (family.append (argRun.append imports)))))
  have toNative : t.regs.rsp = initial.regs.rsp - 192 := by
    rw [sp, argSP, wPrep.stack, sockaddrAddress, BitVec.sub_sub]
    rfl
  have amount : w.regs.rax = BitVec.ofNat 64 (datagramLayout socket endpoint).length := layout
  have nativeRet : t.mem.readSize .q t.regs.rsp = initial.rip + 117 := by
    simpa only [returnPC, callOffset, BitVec.add_assoc] using callRet
  have args := sameArgs.trans (native_argument_values entry wPrep amount)
  have atDestination (i : Nat) (fit : i < 32) : t.mem.read (sockaddrAddress initial + BitVec.ofNat 64 i) =
      ((datagramLayout socket endpoint).byte i).toBitVec := by
    rw [callMemory, Discv5.Bucket.X86_64.writeN_outside, argMem]
    · exact bytes i fit
    · intro j fits equal
      rw [argSP, wPrep.stack, sockaddrAddress, BitVec.sub_sub] at equal
      change initial.regs.rsp - 184#64 + BitVec.ofNat 64 i =
        initial.regs.rsp - 192#64 + BitVec.ofNat 64 j at equal
      bv_omega
  have update : t.mem = child.mem.writeN (initial.regs.rsp - 192) (initial.rip + 117) 8 := by
    rw [callMemory, argMem, argSP, wPrep.stack, sockaddrAddress, BitVec.sub_sub, show w.mem = child.mem from rfl]
    simp [returnPC, callOffset, BitVec.add_assoc]
  have kept : Linux.Saved initial t := by
    intro i hi
    refine Eq.trans ?_ (childSaved i hi)
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro j hj
    rw [update]
    apply Discv5.Bucket.X86_64.writeN_outside
    intro q hq same
    exact Linux.slots_separate entry.stackRoom (x := i+1) (y := 24)
      (by omega) (by decide) (by omega) (by decide) (by omega) hj hq same
  have event : Linux.encodeEvent initial t {} := by
    have valid := entry.dataValid (Linux.eventRegion initial) (by simp [writableRegions])
    have same (off : Nat) (fit : off + 8 ≤ 24) :
        t.mem.readSize .q (initial.regs.rdx + BitVec.ofNat 64 off) =
          child.mem.readSize .q (initial.regs.rdx + BitVec.ofNat 64 off) := by
      apply Discv5.Bucket.X86_64.read_word_unchanged
      intro j hj
      rw [update]
      apply Discv5.Bucket.X86_64.writeN_outside
      intro q hq equal
      have inEvent := shift_span valid fit j hj
      have inStack := stack_span entry (n := 192) (off := 0) (i := q) (by decide) (by omega)
      exact stack_separate_event entry _ (by simpa only [BitVec.add_zero] using inStack)
        (equal ▸ inEvent)
    have size := same 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at size
    exact ⟨size.trans childEvent.1, (same 8 (by decide)).trans childEvent.2.1,
      (same 16 (by decide)).trans childEvent.2.2⟩
  have eventAddr : t.regs.r12 = initial.regs.rdx :=
    afterR12.trans ((argumentSetup_effect w wPrep.live).2.2.2.2.trans wPrep.event)
  refine ⟨_, t, combined, ?_, atAPI, live, toNative, nativeRet,
    native_argument_permissions entry args, stable, exact_request entry stable args atDestination,
    kept, event, eventAddr, ?_, args⟩
  · simp [startLen, kindLen, callLen, childLen, familyLen, argLen, importsLen]
    omega
  · simp only [List.append_nil, startTrace, kindTrace, callTrace, childTrace, familyTrace, argTrace,
      importTrace, sendPrefixTrace, destinationTrace, List.append_assoc]


theorem cancellation_reachable {api g table socket endpoint payload initial}
    (entry : ScopedEntry api g table socket (.send endpoint payload) initial)
    (nonempty : (datagramLayout socket endpoint).length ≠ 0)
    (enabled : api.cancellationEnabled = true) (reason : Cancellation) :
    ∃ trace, Handoff api g table socket initial trace reason ∧ trace.length ≤ 58 ∧
      trace = sendPrefixTrace initial ++ [.send api.sendto (issuedArguments initial socket endpoint payload.length) (initial.regs.rsp - 192)] := by
  obtain ⟨trace, current, run, length, native, live, sp, _, permitted, _, request, _, _, _, observedPrefix, args⟩ :=
    native_reachable entry nonempty
  have away : current.rip ≠ continuation initial := by
    rw [native]
    intro same
    have distinct := entry.distinctReturns
    simp [same] at distinct
  have descriptor : (asRequest current socket).descriptor = socket.descriptor :=
    congrArg Request.descriptor request
  refine ⟨trace ++ [.send current.rip (arguments current) current.regs.rsp],
    .atSend run away (.cancelled reason enabled native live permitted entry.owns descriptor), ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · rw [observedPrefix, native, args, sp]

end Discv5.ShellSend.X86_64.MacOS
