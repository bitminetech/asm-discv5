import Proofs.Discv5ShellReceiveX86_64LinuxWait
import Proofs.Discv5ShellReceiveX86_64LinuxPrefix
import Proofs.Discv5ShellReceiveX86_64LinuxDeliveryMemory
import Proofs.Discv5ShellReceiveX86_64LinuxEndpoint
import Proofs.Discv5ShellEndpointX86_64Scope

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (ClockCompletion)
open Discv5.Bucket.X86_64 (read_word_unchanged writeN_outside)

set_option maxRecDepth 4096
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

def ReceivedSockaddr (trap : Cpu) (c : ReceiveCompletion) : Discv5.ShellEndpoint.Sockaddr :=
  Discv5.ShellEndpoint.X86_64.fields .linux
    {trap with
      regs := {trap.regs with rdi := trap.regs.r8}
      mem := c.write trap}

/-- Decoder agreement is part of the native datagram receipt. For IPv4 the
normalized result ignores untouched bytes after the native 16-byte address.
The caller and its decoder still observe the actual scratch bytes. -/
structure ReceiveReceipt (socket : Socket) (c : ReceiveCompletion) : Prop where
  reply : c.reply.Valid .linux ⟨socket, packetCapacity, senderCapacity⟩
  sender : ∀ trap packet, c.reply = .transferred packet →
    Discv5.ShellEndpoint.reference (ReceivedSockaddr trap c) = Discv5.ShellEndpoint.reference packet.sender

theorem recv_body {g table socket deadline s u} (e : Entry g table socket deadline s)
    (body : BodyState s u) (pc : u.rip = pcAt s.rip ⟨46, by decide⟩)
    (completion : ReceiveCompletion) (receipt : ReceiveReceipt socket completion) :
    ∃ v trap trace, Replay s.rip (continuation s) s.regs.rsp u trace [.receive (recvCall trap) completion] v ∧
      BodyState s v ∧
      (v.rip = match completion.reply with
        | .transferred _ => pcAt s.rip ⟨57, by decide⟩
        | _ => pcAt s.rip ⟨75, by decide⟩) ∧ v.regs.rax = completion.register ∧
      v.mem = completion.write trap ∧ trap.regs.r8 = s.regs.rsp - 216 ∧
      recvCall trap = ⟨45, socket.descriptor.toBitVec, s.regs.rdx + 56, 1280, 64,
        u.regs.rsp, senderLengthPointer u, 128⟩ ∧ trace.length ≤ 11 ∧ TraceWithin s trace := by
  let p := recvSetupState u 8
  let w := returnFromTrap p completion.register completion.savedFlags (completion.write p)
  have fd : (u.mem.writeSize .d (u.regs.rsp + 128#64) 128#64).readSize .q u.regs.rbx = socket.descriptor.toBitVec := by
    rw [body.socketPtr, ← e.socketEncoding]
    apply read_word_unchanged
    intro k within
    have inside : (context s).Contains (s.regs.rdi + BitVec.ofNat 64 k) :=
      Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp)) (by change k < 64; omega)
    have outside := e.inputApart (context s) (by simp) _ inside
    exact (poll_store_frame e body.stack 128 (by decide) 128 u.mem _ outside).trans (body.frame _ outside)
  obtain ⟨_, _, setupMem, regs, df⟩ := recv_layout pc body.live _ fd 8 (by decide)
  obtain ⟨rhead, pp, pl, pf, number, call⟩ :=
    recv_arguments_exact e pc body.live body.stack body.frame body.socketPtr body.eventPtr
  have rRecv := recv_trap_replay e pl pf pp number completion
  have sp := congrArg Regs.rsp regs
  have rb := congrArg Regs.rbx regs
  have rp := congrArg Regs.rbp regs
  have r12 := congrArg Regs.r12 regs
  have inside := congrArg Regs.rsi regs
  have found := congrArg Regs.r8 regs
  have length := congrArg Regs.r9 regs
  have payload : p.regs.rsi = s.regs.rdx + 56 := by
    change p.regs.rsi = u.regs.r12 + 56 at inside
    rw [inside, body.eventPtr]
  have nativeSender : p.regs.r8 = s.regs.rsp - 216 := found.trans body.stack
  have nativeLength : p.regs.r9 = s.regs.rsp - 216 + 128 := by
    change p.regs.r9 = senderLengthPointer u at length
    rw [length]
    simp [senderLengthPointer, body.stack]
  have wp : w.rip = pcAt s.rip ⟨55, by decide⟩ := by
    change p.rip + 2 = _
    rw [pp]
    simp [pcAt, offsets, BitVec.add_assoc]
  have wf : Frame s w := LocalFrame.weak pf (recv_frame e payload nativeSender nativeLength completion)
  have pLocal : LocalFrame s u.mem p.mem := by
    rw [setupMem]
    exact local_stack_store e body.stack 128 4 (by decide) u.mem 128
  have ws : SavedWords s w.mem :=
    SavedWords.preserve e body.saved (pLocal.trans (recv_frame e payload nativeSender nativeLength completion))
  have wd : w.flags.df = false := df.trans body.direction
  have wSp : w.regs.rsp = s.regs.rsp - 216 := sp.trans body.stack
  have wRbx : w.regs.rbx = s.regs.rdi := rb.trans body.socketPtr
  have wRbp : w.regs.rbp = s.regs.rsi := rp.trans body.deadlinePtr
  have wR12 : w.regs.r12 = s.regs.rdx := r12.trans body.eventPtr
  let v := {recvStatusAfter w with rip := (if errorFloor.toNat ≤ w.regs.rax.toNat
    then pcAt s.rip ⟨75, by decide⟩ else pcAt s.rip ⟨57, by decide⟩)}
  obtain ⟨rstatus, vm, vg, vl, vd, statusWithin⟩ := recv_status_route e wp pl wf
  change v.mem = w.mem at vm
  change v.regs = w.regs at vg
  change v.ms = none at vl
  change v.flags.df = w.flags.df at vd
  have vf : Frame s v := by simpa [Frame, vm] using wf
  have vb : BodyState s v := ⟨vl, vf, by rw [vg, wSp], by rw [vg, wRbx], by rw [vg, wRbp],
    by rw [vg, wR12], vd.trans wd, by rw [vm]; exact ws⟩
  have setupWithin := recv_setup_within e pc body.live fd body.stack body.socketPtr (n := 8) (by decide)
  have trapWithin : TraceWithin s [.recv p.rip (recvCall p)] :=
    .single (recv_within (parent_fetch_within (length := 2) e pp (by decide))
      (recvArea_of_arguments e payload nativeSender nativeLength))
  refine ⟨v, p, _, (rhead.append rRecv).append rstatus, vb, ?_, by rw [vg]; rfl, vm, nativeSender,
    call, by simp [recvSetupTrace], (setupWithin.append trapWithin).append statusWithin⟩
  have wrax : w.regs.rax = completion.register := rfl
  have actual := receipt.reply
  change (if errorFloor.toNat ≤ w.regs.rax.toNat then _ else _) = _
  rw [wrax]
  cases h : completion.reply with
  | transferred packet =>
    have small : min packetCapacity packet.bytes.length ≤ 1280 := Nat.min_le_left ..
    have normal : ¬ errorFloor.toNat ≤ (BitVec.ofNat 64 (min packetCapacity packet.bytes.length)).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change ¬ 18446744073709547521 ≤ _
      omega
    simp only [ReceiveCompletion.register, h, if_neg normal]
  | oversized packet =>
    rw [h] at actual
    cases actual.1
  | failed errno writes =>
    rw [h] at actual
    simp only [ReceiveCompletion.register, h, if_pos (failed_is_negative errno actual.1)]

def IdleHeader (s u : Cpu) (errno : Val) : Prop :=
  u.mem.readSize .q s.regs.rdx = 24 ∧ u.mem.readSize .q (s.regs.rdx + 8) = 8 ∧
    u.mem.readSize .q (s.regs.rdx + 16) = errno

theorem idle_header_image (s u : Cpu) (m : Mem) (errno : Val)
    (memory : u.mem = idleMemory m s.regs.rdx errno) : IdleHeader s u errno := by
  let base := s.regs.rdx
  have retained (readOff writeOff : Nat) (fromFit : readOff ≤ 16) (toFit : writeOff ≤ 16)
      (apart : ∀ i < 8, ∀ j < 8, readOff+i ≠ writeOff+j) (before : Mem) (value : Val) :
      (before.writeSize .q (base + BitVec.ofNat 64 writeOff) value).readSize .q (base + BitVec.ofNat 64 readOff) =
        before.readSize .q (base + BitVec.ofNat 64 readOff) := by
    apply read_word_unchanged
    intro i hi
    apply writeN_outside
    intro j hj
    change j < 8 at hj
    exact no_slot_overlap base readOff writeOff i j (by omega) (by omega) (apart i hi j hj)
  have first := retained 0 16 (by decide) (by decide) (by omega)
    ((m.writeSize .q base 24).writeSize .q (base+8) 8) errno
  have firstAgain := retained 0 8 (by decide) (by decide) (by omega) (m.writeSize .q base 24) 8
  have second := retained 8 16 (by decide) (by decide) (by omega)
    ((m.writeSize .q base 24).writeSize .q (base+8) 8) errno
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first firstAgain
  unfold IdleHeader
  rw [memory]
  change _ ∧ _ ∧ _
  refine ⟨?_, ?_, Discv5.Bucket.X86_64.read_write_word _ _ _⟩
  · exact first.trans (firstAgain.trans (Discv5.Bucket.X86_64.read_write_word _ _ _))
  · exact second.trans (Discv5.Bucket.X86_64.read_write_word _ _ _)

theorem finish_idle_event {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨77, by decide⟩) (live : u.ms = none) (stable : Frame s u)
    (output : u.regs.r12 = s.regs.rdx) (sp : u.regs.rsp = s.regs.rsp - 216)
    (direction : u.flags.df = false) (errno : Val) (status : u.regs.r13 = errno) :
    ∃ v trace, Replay s.rip (continuation s) s.regs.rsp u trace [] v ∧
      v.rip = pcAt s.rip ⟨80, by decide⟩ ∧ v.ms = none ∧ Frame s v ∧
      v.regs.rsp = s.regs.rsp - 216 ∧ v.flags.df = false ∧ IdleHeader s v errno ∧ LocalFrame s u.mem v.mem ∧ trace.length ≤ 3 ∧ TraceWithin s trace := by
  obtain ⟨run, ip, alive, regs, flags, mem, vframe, inside⟩ := write_idle e pc live stable output
  let v := idleWritten u
  have rsp := congrArg Regs.rsp regs
  have df := congrArg Flags.df flags
  have image : v.mem = idleMemory u.mem s.regs.rdx errno := by rw [← status]; exact mem
  refine ⟨v, _, run, ip, alive, vframe, rsp.trans sp, df.trans direction,
    idle_header_image s v u.mem errno image, ?_, by simp, inside⟩
  rw [image]
  have w0 : LocalFrame s u.mem (u.mem.writeSize .q s.regs.rdx 24) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      local_output_store e 0 (by decide) u.mem 24
  exact (w0.trans (local_output_store e 8 (by decide) _ 8)).trans
    (local_output_store e 16 (by decide) _ errno)

theorem endpoint_input_received {s u trap : Cpu} (c : ReceiveCompletion)
    (mem : u.mem = c.write trap) (ptr : trap.regs.r8 = s.regs.rsp - 216)
    (source : (calledEndpoint s u).regs.rdi = s.regs.rsp - 216)
    (childMem : (calledEndpoint s u).mem = u.mem.writeSize .q (s.regs.rsp - 224) (endpointResume s.rip)) :
    Discv5.ShellEndpoint.X86_64.fields .linux (calledEndpoint s u) = ReceivedSockaddr trap c := by
  unfold ReceivedSockaddr
  apply Discv5.ShellEndpoint.X86_64.fields_agree
  · exact source.trans ptr.symm
  · intro i fit
    change (calledEndpoint s u).mem.read ((calledEndpoint s u).regs.rdi + BitVec.ofNat 64 i) =
      (c.write trap).read (trap.regs.r8 + BitVec.ofNat 64 i)
    rw [childMem, source, ptr, ← mem]
    apply writeN_outside
    intro j hj
    change j < 8 at hj
    have shift : s.regs.rsp - 216 = s.regs.rsp - 224 + BitVec.ofNat 64 8 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [shift]
    have apart := no_slot_overlap (s.regs.rsp - 224) 8 0 i j (by omega) (by omega) (by omega)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using apart

inductive WaitResult
  | idle (errno : Val)
  | ready

def WaitResult.cursor (s u : Cpu) : WaitResult → Prop
  | .idle errno => u.rip = pcAt s.rip ⟨77, by decide⟩ ∧ u.regs.r13 = errno
  | .ready => u.rip = pcAt s.rip ⟨46, by decide⟩

def WaitResult.ofPoll (reply : PollReply) : WaitResult :=
  match reply with
  | .failed errno => .idle (BitVec.ofNat 64 errno.toNat)
  | .timedOut => .idle 0
  | .signaled _ => .ready

theorem stop_after_poll {g table socket deadline s u} (e : Entry g table socket deadline s)
    (body : BodyState s u) (completion : PollCompletion) (elapsed : Val)
    (resume : u.rip = PollResume s.rip completion elapsed) (status : u.regs.rax = completion.register)
    (clear : match completion.reply with | .failed _ => True | _ => u.regs.r13 = 0)
    (noRecheck : completion.reply = .timedOut → elapsed = 0) :
    ∃ v trace, Replay s.rip (continuation s) s.regs.rsp u trace [] v ∧
      BodyState s v ∧ (WaitResult.ofPoll completion.reply).cursor s v ∧ trace.length ≤ 2 ∧ TraceWithin s trace := by
  cases h : completion.reply with
  | timedOut =>
    have ip : u.rip = pcAt s.rip ⟨77, by decide⟩ := by simpa [PollResume, h, noRecheck h] using resume
    exact ⟨u, [], .done _, body, ⟨ip, by simpa only [h] using clear⟩, by simp, by intro obs h; cases h⟩
  | signaled bits =>
    exact ⟨u, [], .done _, body, by simpa [PollResume, h] using resume, by simp, by intro obs h; cases h⟩
  | failed errno =>
    have ip : u.rip = pcAt s.rip ⟨75, by decide⟩ := by simpa [PollResume, h] using resume
    obtain ⟨run, pc, mem, live, regs, df, inside⟩ := positive_errno e ip body.live body.frame
    let v := statusInverted u
    change v.mem = u.mem at mem
    have stable : Frame s v := by simpa only [Frame, mem] using body.frame
    have next : BodyState s v :=
      ⟨live, stable, by rw [regs]; exact body.stack, by rw [regs]; exact body.socketPtr,
        by rw [regs]; exact body.deadlinePtr, by rw [regs]; exact body.eventPtr, df.trans body.direction, by rw [mem]; exact body.saved⟩
    have err : v.regs.r13 = BitVec.ofNat 64 errno.toNat := by
      rw [regs]
      change -u.regs.rax = _
      simp [status, PollCompletion.register, h]
    exact ⟨v, _, run, next, ⟨pc, err⟩, by simp, inside⟩

/-- Native samples are successful with the granted timespec and unmodified
direct Linux dispatch. A real timestamp of zero remains a successful sample.
The timer geometry is required only when the initial positive wait reports
zero and a second sample is therefore requested. -/
structure ConfirmReceipt (deadline : UInt64) (first second : ClockCompletion) where
  samples : LinuxWait.Samples
  reads : samples.Reads (observedClock first.reply) (observedClock second.reply)
  elapsed : samples.TimerFired (LinuxWait.relativeNs deadline (observedClock first.reply))

inductive WaitPlan (socket : Socket) (deadline : UInt64)
    (first : ClockCompletion) (primary : PollCompletion) : Type where
  | terminal (done : primary.reply = .timedOut →
      remaining deadline (observedClock first.reply).encoded = 0)
  | confirm (positive : 0 < remaining deadline (observedClock first.reply).encoded)
      (expired : primary.reply = .timedOut) (second : ClockCompletion)
      (receipt : ConfirmReceipt deadline first second) (finished :
        deadline.toNat ≤ (observedClock second.reply).encoded.toNat)
  | fallback (positive : 0 < remaining deadline (observedClock first.reply).encoded)
      (expired : primary.reply = .timedOut) (second : ClockCompletion)
      (receipt : ConfirmReceipt deadline first second) (ahead :
        (observedClock second.reply).encoded.toNat < deadline.toNat)
      (following : PollCompletion) (reply : PollReceipt ⟨socket, .infinite⟩ following)

def WaitPlan.expected {socket deadline first primary} :
    WaitPlan socket deadline first primary → WaitResult
  | .terminal _ => .ofPoll primary.reply
  | .confirm .. => .idle 0
  | .fallback _ _ _ _ _ following _ => .ofPoll following.reply

inductive WaitPlan.Effects {socket deadline first primary}
    (plan : WaitPlan socket deadline first primary) : List Effect → Prop where
  | terminal (done) (call : PollCall) (shape : plan = .terminal done) :
      plan.Effects [.clock first, .poll call primary]
  | confirm (positive expired second receipt finished) (call : PollCall)
      (shape : plan = .confirm positive expired second receipt finished) :
      plan.Effects [.clock first, .poll call primary, .clock second]
  | fallback (positive expired second receipt ahead following reply) (firstCall nextCall : PollCall)
      (shape : plan = .fallback positive expired second receipt ahead following reply) :
      plan.Effects [.clock first, .poll firstCall primary, .clock second, .poll nextCall following]

theorem WaitPlan.Effects.bound {socket deadline first primary}
    {plan : WaitPlan socket deadline first primary} {effects : List Effect}
    (shape : plan.Effects effects) : effects.length ≤ 4 := by
  cases shape <;> simp

theorem ConfirmReceipt.saturated {deadline} {first second : ClockCompletion} (receipt : ConfirmReceipt deadline first second)
    (positive : 0 < remaining deadline (observedClock first.reply).encoded)
    (ahead : (observedClock second.reply).encoded.toNat < deadline.toNat) :
    LinuxWait.Saturated receipt.samples.waitEntryHostNs
      (LinuxWait.relativeNs deadline (observedClock first.reply)) := by
  apply LinuxWait.early_expiry_is_saturated receipt.reads _ receipt.elapsed ahead
  unfold remaining at positive
  omega

theorem wait_path {g table socket deadline s} (e : Entry g table socket deadline s)
    (first : ClockCompletion) (primary : PollCompletion)
    (native : PollReceipt ⟨socket, .finite (remaining deadline (observedClock first.reply).encoded)⟩ primary)
    (plan : WaitPlan socket deadline first primary) :
    ∃ v trace effects, Replay s.rip (continuation s) s.regs.rsp s trace effects v ∧
      BodyState s v ∧ plan.expected.cursor s v ∧ plan.Effects effects ∧ trace.length ≤ 98 ∧ TraceWithin s trace := by
  obtain ⟨t, _, rStart, tb, tp, tr, td, _, _, startBound, startWithin⟩ := run_first_clock_and_setup e first
  obtain ⟨p, _, firstCall, rPoll, pb, pp, pr, pe, _, pollBound, pollWithin⟩ := poll_body e tb tp (.inr td) primary native
  let deltaWord := delta deadline.toBitVec (Discv5.ShellNow.reference first.reply)
  have pollRoute : p.rip = PollResume s.rip primary deltaWord := by simpa only [tr] using pp
  have dToNat : deltaWord.toNat = remaining deadline (observedClock first.reply).encoded := read_delta _ _
  have numeric (hz : remaining deadline (observedClock first.reply).encoded = 0) : deltaWord = 0 :=
    BitVec.eq_of_toNat_eq (dToNat.trans hz)
  have clockEntry (positive : 0 < remaining deadline (observedClock first.reply).encoded)
      (expire : primary.reply = .timedOut) : p.rip = pcAt s.rip ⟨40, by decide⟩ := by
    have nonzero : deltaWord ≠ 0 := by
      intro bad
      rw [bad] at dToNat
      change 0 = _ at dToNat
      omega
    simpa only [PollResume, expire, if_neg nonzero] using pollRoute
  have initial := rStart.append rPoll
  have initialWithin := startWithin.append pollWithin
  cases plan with
  | terminal done =>
    obtain ⟨v, _, tail, vb, route, tailBound, tailWithin⟩ :=
      stop_after_poll e pb primary deltaWord pollRoute pr pe (fun expired => numeric (done expired))
    refine ⟨v, _, _, initial.append tail, vb, route, .terminal done firstCall rfl, ?_, initialWithin.append tailWithin⟩
    simp only [List.length_append]
    omega
  | confirm positive expired second receipt reached =>
    have arrival : deadline.toBitVec.toNat ≤ (Discv5.ShellNow.reference second.reply).toNat := by
      rw [← observed_clock_word]
      exact reached
    obtain ⟨v, _, step, vb, er, stepBound, stepWithin, ip⟩ := confirm_deadline_and_route e pb (clockEntry positive expired) second
    have clean : p.regs.r13 = 0 := by simpa only [expired] using pe
    refine ⟨v, _, _, initial.append step, vb,
      ⟨by simpa only [if_pos arrival] using ip, er.trans clean⟩,
      .confirm positive expired second receipt reached firstCall rfl, ?_, initialWithin.append stepWithin⟩
    simp only [List.length_append]
    omega
  | fallback positive expired second receipt ahead following nativeFollowing =>
    have notArrived : ¬ deadline.toBitVec.toNat ≤ (Discv5.ShellNow.reference second.reply).toNat := by
      rw [← observed_clock_word]
      exact Nat.not_le.mpr ahead
    obtain ⟨v, _, step, vb, _, stepBound, stepWithin, route⟩ := confirm_deadline_and_route e pb (clockEntry positive expired) second
    simp only [if_neg notArrived] at route
    obtain ⟨z, _, nextCall, rNext, zb, zp, zr, ze, _, nextBound, nextWithin⟩ := poll_body e vb route.1 (.inl route.2.1) following nativeFollowing
    obtain ⟨res, _, tail, resb, rr, tailBound, tailWithin⟩ := stop_after_poll e zb following v.regs.r14 zp zr ze
      (fun timed => False.elim (valid_unarmed_reply nativeFollowing timed))
    refine ⟨res, _, _, ((initial.append step).append rNext).append tail, resb, rr,
      .fallback positive expired second receipt ahead following nativeFollowing firstCall nextCall rfl, ?_,
      ((initialWithin.append stepWithin).append nextWithin).append tailWithin⟩
    simp only [List.length_append]
    omega

/-- State at a real native call while the kernel has not supplied a reply. -/
structure PendingPoll (s p : Cpu) where
  live : p.ms = none
  stable : Frame s p
  pollPC : p.rip = s.rip + pollSite
  number : p.regs.rax = 271
  byteImage : fetch p 2 = [0x0f, 0x05]
  area : PollArea s p
  executable : FetchWithin s p.rip 2

theorem pending_at_poll {g table socket deadline s u} (e : Entry g table socket deadline s)
    (body : BodyState s u) (pc : u.rip = pcAt s.rip ⟨24, by decide⟩)
    (timeout : u.regs.rdx = 0 ∨ u.regs.rdx = secondsPointer u) :
    ∃ p trace, Replay s.rip (continuation s) s.regs.rsp u trace [] p ∧ PendingPoll s p ∧
      pollCall p = ⟨271, pollDescriptorPointer u, 1, u.regs.rdx, 0, 8,
        socket.descriptor.toBitVec.truncate 32, 1, if u.regs.rdx = 0 then none else
          some (u.mem.readSize .q (secondsPointer u), u.mem.readSize .q (nanosecondsPointer u))⟩ ∧
      TraceWithin s trace ∧ trace.length = 8 := by
  obtain ⟨run, ip, live, frame, number, call⟩ :=
    poll_arguments_exact e pc body.live body.stack body.frame body.socketPtr timeout
  let p := pollSetupState u 8
  have site : p.rip = s.rip + pollSite := by
    rw [ip]
    rfl
  have bytes : fetch p 2 = [0x0f, 0x05] := by
    exact actual_fetch e frame ⟨32, by decide⟩ ip
  have descriptor := congrArg PollCall.fds call
  change p.regs.rdi = pollDescriptorPointer u at descriptor
  have timeoutField := congrArg PollCall.timeout call
  change p.regs.rdx = u.regs.rdx at timeoutField
  have area : PollArea s p :=
    pollArea_of_arguments e (by rw [descriptor]; simp [pollDescriptorPointer, body.stack])
      (by rw [timeoutField]; simpa [secondsPointer, body.stack] using timeout)
  have inside := poll_setup_within e pc body.live (body.socketPtr ▸ socket_word e body.frame)
    body.stack body.socketPtr (n := 8) (by decide)
  exact ⟨p, _, run, ⟨live, frame, site, number, bytes, area, parent_fetch_within e ip (by decide)⟩,
    call, inside, by simp [pollSetupTrace]⟩

theorem pending_initial {g table socket deadline s} (e : Entry g table socket deadline s)
    (c : ClockCompletion) :
    ∃ p trace effects, Replay s.rip (continuation s) s.regs.rsp s trace effects p ∧ PendingPoll s p ∧
      effects = [.clock c] ∧ TraceWithin s trace ∧ trace.length ≤ 49 ∧ (pollCall p).timeout ≠ 0 := by
  obtain ⟨u, _, start, body, pc, _, ptr, _, _, bound, startWithin⟩ := run_first_clock_and_setup e c
  obtain ⟨p, _, run, stop, call, setupWithin, setupBound⟩ := pending_at_poll e body pc (.inr ptr)
  have placed := congrArg PollCall.timeout call
  refine ⟨p, _, _, start.append run, stop, rfl, startWithin.append setupWithin, ?_, ?_⟩
  · simp only [List.length_append]; omega
  · change (pollCall p).timeout = u.regs.rdx at placed
    rw [placed, ptr, secondsPointer, body.stack]
    intro bad
    have badNat := congrArg BitVec.toNat bad
    have enough := e.stackRoom
    have max := s.regs.rsp.isLt
    have noWrap : (216 : Val) ≤ s.regs.rsp := by
      change 216 ≤ s.regs.rsp.toNat
      omega
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le noWrap] at badNat
    change (s.regs.rsp.toNat - 216 + 144) % 2 ^ 64 = 0 at badNat
    rw [Nat.mod_eq_of_lt (by omega)] at badNat
    omega

theorem pending_after_saturated {g table socket deadline s} (e : Entry g table socket deadline s)
    (first : ClockCompletion) (primary : PollCompletion)
    (native : PollReceipt ⟨socket, .finite (remaining deadline (observedClock first.reply).encoded)⟩ primary)
    (positive : 0 < remaining deadline (observedClock first.reply).encoded)
    (expired : primary.reply = .timedOut) (second : ClockCompletion)
    (receipt : ConfirmReceipt deadline first second)
    (ahead : (observedClock second.reply).encoded.toNat < deadline.toNat) :
    ∃ p trace call, Replay s.rip (continuation s) s.regs.rsp s trace [.clock first, .poll call primary, .clock second] p ∧
      PendingPoll s p ∧ TraceWithin s trace ∧ trace.length ≤ 88 ∧ (pollCall p).timeout = 0 ∧
      LinuxWait.Saturated receipt.samples.waitEntryHostNs
        (LinuxWait.relativeNs deadline (observedClock first.reply)) := by
  obtain ⟨u, _, head, body, pc, deltaSet, ptr, _, _, headBound, headWithin⟩ := run_first_clock_and_setup e first
  obtain ⟨v, _, call, waited, vb, ip, _, _, _, waitBound, waitWithin⟩ := poll_body e body pc (.inr ptr) primary native
  have nonzero : u.regs.r14 ≠ 0 := by
    intro zero
    have value := read_delta deadline first.reply
    rw [← deltaSet, zero] at value
    change 0 = _ at value
    omega
  have needsClock : v.rip = pcAt s.rip ⟨40, by decide⟩ := by
    simpa only [PollResume, expired, if_neg nonzero] using ip
  obtain ⟨z, _, rechecked, zb, _, recheckBound, recheckWithin, route⟩ := confirm_deadline_and_route e vb needsClock second
  have notReached : ¬ deadline.toBitVec.toNat ≤ (Discv5.ShellNow.reference second.reply).toNat := by
    rw [← observed_clock_word]
    exact Nat.not_le.mpr ahead
  simp only [if_neg notReached] at route
  obtain ⟨p, _, park, stop, finalCall, parkWithin, parkBound⟩ := pending_at_poll e zb route.1 (.inl route.2.1)
  have timeout := congrArg PollCall.timeout finalCall
  refine ⟨p, _, call, ((head.append waited).append rechecked).append park, stop,
    ((headWithin.append waitWithin).append recheckWithin).append parkWithin, ?_,
    timeout.trans route.2.1, receipt.saturated positive ahead⟩
  simp only [List.length_append]
  omega

private def writeBytesAt (m : Mem) (base : Val) (bytes : List UInt8) (k : Nat) : Mem :=
  (bytes.zipIdx k).foldl (fun data (byte, i) => data.write (base + BitVec.ofNat 64 i) byte.toBitVec) m

private theorem write_bytes_before (m : Mem) (base : Val) (bytes : List UInt8) (k j : Nat)
    (before : j < k) (bounds : k + bytes.length < 2^64) :
    (writeBytesAt m base bytes k).read (base + BitVec.ofNat 64 j) =
      m.read (base + BitVec.ofNat 64 j) := by
  induction bytes generalizing m k with
  | nil => rfl
  | cons byte rest ih =>
    change (writeBytesAt (m.write (base + BitVec.ofNat 64 k) byte.toBitVec) base rest (k+1)).read
      (base + BitVec.ofNat 64 j) = _
    rw [ih _ _ (by omega) (by simp at bounds; omega), Mem.read_write_ne]
    intro equal
    have a := (BitVec.add_right_inj base).mp equal
    have vals := congrArg BitVec.toNat a
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by simp at bounds; omega : j < 2^64),
      Nat.mod_eq_of_lt (by simp at bounds; omega : k < 2^64)] at vals
    omega

private theorem read_written_data (m : Mem) (base : Val) (bytes : List UInt8) (k i : Nat)
    (fit : i < bytes.length) (bounds : k + bytes.length < 2^64) :
    (writeBytesAt m base bytes k).read (base + BitVec.ofNat 64 (k+i)) = bytes[i].toBitVec := by
  induction bytes generalizing m k i with
  | nil => cases fit
  | cons byte rest ih =>
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      change (writeBytesAt (m.write (base + BitVec.ofNat 64 k) byte.toBitVec) base rest (k+1)).read
        (base + BitVec.ofNat 64 k) = _
      rw [write_bytes_before _ _ _ _ _ (by omega) (by simp at bounds; omega), Mem.read_write_same]
    | succ i =>
      have place : k + (i+1) = k+1+i := by omega
      simp only [List.getElem_cons_succ]
      rw [place]
      exact ih _ (k+1) i (by simp at fit; omega) (by simp at bounds; omega)

private theorem write_partial_outside {n : Nat} (m : Mem) (ptr a : Val) (bytes : List (Fin n × UInt8))
    (outside : ∀ j < n, a ≠ ptr + BitVec.ofNat 64 j) :
    (writePartial m ptr bytes).read a = m.read a := by
  induction bytes generalizing m with
  | nil => rfl
  | cons item rest ih =>
    change (writePartial (m.write (ptr + BitVec.ofNat 64 item.1.val) item.2.toBitVec) ptr rest).read a = _
    rw [ih, Mem.read_write_ne _ _ _ _ (outside _ item.1.isLt)]

theorem native_payload {g table socket deadline s trap} (e : Entry g table socket deadline s)
    (c : ReceiveCompletion) (packet : Datagram) (transferred : c.reply = .transferred packet)
    (buffer : trap.regs.rsi = s.regs.rdx + 56) (sender : trap.regs.r8 = s.regs.rsp - 216)
    (length : trap.regs.r9 = s.regs.rsp - 216 + 128) :
    PayloadBytes (c.write trap) s.regs.rdx (packet.bytes.take packetCapacity) := by
  let bytes := packet.bytes.take packetCapacity
  let data := writeBytes trap.mem trap.regs.rsi bytes
  let withSender := writePartial data trap.regs.r8 c.senderBytes
  have small : bytes.length ≤ 1280 := by simp only [bytes, List.length_take]; exact Nat.min_le_left _ _
  intro i within
  let address := s.regs.rdx + BitVec.ofNat 64 (56+i)
  change i < bytes.length at within;

  have out : (eventRegion s).Contains address := event_byte e (by change 56+i < 1336; omega)
  have present : data.read address = bytes[i].toBitVec := by
    have got := read_written_data trap.mem trap.regs.rsi bytes 0 i within (by omega)
    change data.read (trap.regs.rsi + BitVec.ofNat 64 (0+i)) = _ at got
    rw [buffer] at got
    have offset : trap.regs.rsi + BitVec.ofNat 64 i = address := by
      rw [buffer, BitVec.add_assoc]
      change s.regs.rdx + (BitVec.ofNat 64 56 + BitVec.ofNat 64 i) = _
      rw [← BitVec.ofNat_add]
    simpa only [Nat.zero_add, ← buffer, offset] using got
  have keep : withSender.read address = data.read address := by
    apply write_partial_outside
    intro j fit equal
    have place := stack_span e (width := 216) (off := 0) (i := j) (by decide)
      (by change j < 128 at fit; omega)
    rw [sender] at equal
    have atStack : (frame s.regs.rsp).Contains address := by
      rw [equal]
      simpa only [BitVec.add_zero] using place
    exact e.outputApart address atStack out
  have mem : c.write trap = c.reportedSenderLength.elim withSender fun n =>
      withSender.writeSize .d trap.regs.r9 (n.zeroExtend 64) := by rw [ReceiveCompletion.write, transferred]
  change (c.write trap).read address = _
  rw [mem]
  cases c.reportedSenderLength with
  | none => exact keep.trans present
  | some n =>
    change (withSender.writeSize .d trap.regs.r9 (n.zeroExtend 64)).read address = _
    unfold Mem.writeSize
    rw [writeN_outside]
    · exact keep.trans present
    · intro j fit equal
      have place := stack_span e (width := 216) (off := 128) (i := j) (by decide)
        (by change j < 4 at fit; omega)
      rw [length] at equal
      exact e.outputApart address (equal ▸ place) out

def EventImage (s u : Cpu) : Event → Prop
  | .idle errno => IdleHeader s u errno.toBitVec
  | .datagram sender bytes => PacketHeader s u sender bytes

structure ReadyToReturn (s t : Cpu) (event : Event) : Prop where
  resume : t.rip = pcAt s.rip ⟨80, by decide⟩
  live : t.ms = none
  frame : Frame s t
  stack : t.regs.rsp = s.regs.rsp - 216
  direction : t.flags.df = false
  written : EventImage s t event
  saved : SavedWords s t.mem

theorem payload_through_endpoint {g table socket deadline s} {u child after : Cpu}
    (e : Entry g table socket deadline s) (bytes : List UInt8) (bounds : bytes.length ≤ packetCapacity)
    (payload : PayloadBytes u.mem s.regs.rdx bytes)
    (childMem : child.mem = u.mem.writeSize .q (s.regs.rsp - 224) (endpointResume s.rip))
    (out : child.regs.rsi = s.regs.rdx + 16)
    (executed : EndpointExit s child after) : PayloadBytes after.mem s.regs.rdx bytes := by
  intro i fit
  let a := s.regs.rdx + BitVec.ofNat 64 (56+i)
  have max : bytes.length ≤ 1280 := bounds
  have belongs : (eventRegion s).Contains a := event_byte e (by change 56+i < 1336; omega)
  rw [executed.outputFrame, childMem]
  · unfold Mem.writeSize
    rw [writeN_outside]
    · exact payload i fit
    · intro j bound equal
      have addr := stack_span e (width := 224) (off := 0) (i := j) (by decide)
        (by change j < 8 at bound; omega)
      have inStack : (frame s.regs.rsp).Contains a := by
        change a = _ at equal
        rw [equal]
        simpa only [BitVec.add_zero] using addr
      exact e.outputApart a inStack belongs
  · intro write
    change child.regs.rsi.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsi.toNat + 32 at write
    rw [out] at write
    have whole := e.regionsValid (eventRegion s) (by simp)
    change s.regs.rdx.toNat + 1336 ≤ 2 ^ 64 at whole
    have ax : a.toNat = s.regs.rdx.toNat + (56+i) := by
      change (s.regs.rdx + BitVec.ofNat 64 (56+i)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have ox : (s.regs.rdx + 16).toNat = s.regs.rdx.toNat + 16 := by
      rw [BitVec.toNat_add]
      change (s.regs.rdx.toNat + 16) % 2^64 = _
      exact Nat.mod_eq_of_lt (by omega)
    rw [ax, ox] at write
    omega

theorem receive_and_render {g table socket deadline s u} (e : Entry g table socket deadline s)
    (body : BodyState s u) (pc : u.rip = pcAt s.rip ⟨46, by decide⟩)
    (c : ReceiveCompletion) (receipt : ReceiveReceipt socket c) :
    ∃ v trace call, Replay s.rip (continuation s) s.regs.rsp u trace [.receive call c] v ∧
      ReadyToReturn s v (received .linux ⟨socket, packetCapacity, senderCapacity⟩ c.reply) ∧ trace.length ≤ 64 ∧ TraceWithin s trace := by
  obtain ⟨t, trap, _, rRecv, tb, tp, tr, tm, sender, call, recvBound, recvWithin⟩ := recv_body e body pc c receipt
  have accepted := receipt.reply
  cases h : c.reply with
  | failed errno writes =>
    have start : t.rip = pcAt s.rip ⟨75, by decide⟩ := by simpa only [h] using tp
    obtain ⟨run, pp, pm, pl, pr, pd, inside⟩ := positive_errno e start tb.live tb.frame
    let z := statusInverted t
    have fs : Frame s z := by
      change z.mem = t.mem at pm
      simpa only [Frame, pm] using tb.frame
    have regOut : z.regs.r12 = s.regs.rdx := by rw [pr]; exact tb.eventPtr
    have stack : z.regs.rsp = s.regs.rsp - 216 := by rw [pr]; exact tb.stack
    have errorWord : z.regs.r13 = (UInt64.ofNat errno.toNat).toBitVec := by
      rw [pr]
      change -t.regs.rax = BitVec.ofNat 64 errno.toNat
      simp [tr, ReceiveCompletion.register, h]
    obtain ⟨v, _, last, vp, vl, vf, vsp, vd, header, localMem, renderBound, idleWithin⟩ :=
      finish_idle_event e pp pl fs regOut stack (pd.trans tb.direction) _ errorWord
    refine ⟨v, _, recvCall trap, (rRecv.append run).append last, ⟨vp, vl, vf, vsp, vd, header, ?_⟩, ?_,
      (recvWithin.append inside).append idleWithin⟩
    · apply SavedWords.preserve e _ localMem
      rw [pm]
      exact tb.saved
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  | oversized packet =>
    rw [h] at accepted
    cases accepted.1
  | transferred packet =>
    let bytes := packet.bytes.take packetCapacity
    have bounded : bytes.length ≤ packetCapacity := by
      rw [List.length_take]
      exact Nat.min_le_left _ _
    have receiverPtr : trap.regs.rsi = s.regs.rdx + 56 := congrArg RecvCall.buffer call
    have lenP := congrArg RecvCall.lengthWord call
    have lengthPtr : trap.regs.r9 = s.regs.rsp - 216 + 128 := by
      change trap.regs.r9 = senderLengthPointer u at lenP
      rw [lenP]
      simp [senderLengthPointer, body.stack]
    have payload : PayloadBytes t.mem s.regs.rdx bytes := by
      rw [tm]
      exact native_payload e c packet h receiverPtr sender lengthPtr
    have endpointAt : t.rip = pcAt s.rip ⟨57, by decide⟩ := by simpa only [h] using tp
    obtain ⟨invoked, ce, cs, sp, len, source, dest, link, pushed, r12, df, invokeWithin⟩ :=
      invoke_endpoint e endpointAt tb.live tb.frame tb.stack tb.eventPtr
    have input := endpoint_input_received c tm sender source pushed
    have raw := receipt.sender trap packet h
    have expected : Discv5.ShellEndpoint.reference
        (Discv5.ShellEndpoint.X86_64.fields .linux (calledEndpoint s t)) =
          Discv5.ShellEndpoint.reference packet.sender := input ▸ raw
    obtain ⟨after, _, rchild, childBound, exit, childWithin⟩ := replay_endpoint_invoked e ce rfl link cs sp source dest
    have savedLen := exit.preserved .r14 (by simp)
    have savedOut := exit.preserved .r12 (by simp)
    have afterLen : after.regs.r14 = BitVec.ofNat 64 bytes.length := by
      exact savedLen.trans (len.trans (by rw [tr]; simp only [ReceiveCompletion.register, h, bytes, List.length_take]))
    have afterOut : after.regs.r12 = s.regs.rdx := savedOut.trans (r12.trans tb.eventPtr)
    have afterDf : after.flags.df = false := exit.direction.trans (df.trans tb.direction)
    have afterPc : after.rip = pcAt s.rip ⟨61, by decide⟩ := exit.resume.trans link
    have projected := exit.result
    unfold Discv5.ShellEndpoint.X86_64.Result at projected
    rw [expected] at projected
    have headerSender : Discv5.ShellEndpoint.X86_64.readEndpoint after.mem (s.regs.rdx + 16) =
        (Discv5.ShellEndpoint.reference packet.sender).2 := by
      rw [← dest]
      exact projected.2
    have dataAfter : PayloadBytes after.mem s.regs.rdx bytes :=
      payload_through_endpoint e bytes bounded payload pushed dest exit
    obtain ⟨rstatus, mem, regs, live, flags, statusWithin⟩ := endpoint_status_route e afterPc exit.live exit.frame
    let next := endpointResultTarget s after
    change next.mem = after.mem at mem
    change next.regs = {after.regs with r13 := 97} at regs
    change next.ms = none at live
    change next.flags.df = after.flags.df at flags
    have stable : Frame s next := by simpa only [Frame, mem] using exit.frame
    have nOut : next.regs.r12 = s.regs.rdx := by rw [regs]; exact afterOut
    have nSp : next.regs.rsp = s.regs.rsp - 216 := by rw [regs]; exact exit.rsp
    have childSaved : SavedWords s (calledEndpoint s t).mem := by
      rw [pushed]
      exact SavedWords.preserve e tb.saved (local_call_store e _ _)
    have nSaved : SavedWords s next.mem := by
      rw [mem]
      exact SavedWords.preserve e childSaved exit.localFrame
    have nDf : next.flags.df = false := flags.trans afterDf
    have trajectory := ((rRecv.append invoked).append rchild).append rstatus
    have trajectoryWithin := ((recvWithin.append invokeWithin).append childWithin).append statusWithin
    by_cases bad : (Discv5.ShellEndpoint.reference packet.sender).1 = 0
    · have ip : next.rip = pcAt s.rip ⟨77, by decide⟩ := by simp only [next, endpointResultTarget, projected.1, if_pos bad]
      have er : next.regs.r13 = (97 : UInt64).toBitVec := by rw [regs]; rfl
      obtain ⟨v, _, last, vp, vl, vf, vsp, vd, header, localMem, renderBound, idleWithin⟩ :=
        finish_idle_event e ip live stable nOut nSp nDf _ er
      refine ⟨v, _, recvCall trap, trajectory.append last,
        ⟨vp, vl, vf, vsp, vd, ?_, SavedWords.preserve e nSaved localMem⟩, ?_, trajectoryWithin.append idleWithin⟩
      · simpa only [received, bad, if_true, unsupportedFamily, EventImage] using header
      · simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
        omega
    · have ip : next.rip = pcAt s.rip ⟨64, by decide⟩ := by simp only [next, endpointResultTarget, projected.1, if_neg bad]
      have qLen : next.regs.r14 = BitVec.ofNat 64 bytes.length := by rw [regs]; exact afterLen
      have lengthFit : bytes.length < 2^64 := by change bytes.length ≤ 1280 at bounded; omega
      have lengthNat : (BitVec.ofNat 64 bytes.length).toNat = bytes.length := Nat.mod_eq_of_lt lengthFit
      have size : next.regs.r14 ≤ 1280 := by
        change next.regs.r14.toNat ≤ 1280
        rw [qLen, lengthNat]
        exact bounded
      obtain ⟨v, _, render, renderBound, vp, vl, vf, vd, vsp, memory, packetWithin⟩ :=
        finish_packet_event e ip live stable nOut size nDf
      have memImage : v.mem = zeroBytes (packetMemory after.mem s.regs.rdx (BitVec.ofNat 64 bytes.length))
          (s.regs.rdx + BitVec.ofNat 64 (56+bytes.length)) (tailPadding bytes.length) := by
        rw [memory, qLen, mem, padded_count_nat _ (qLen ▸ size), lengthNat, BitVec.ofNat_add]
        congr 2
        rw [BitVec.add_comm]
        rfl
      have header := read_packet_image s v after.mem _ bytes bounded dataAfter headerSender memImage
      have headerFrame : LocalFrame s after.mem
          (packetMemory after.mem s.regs.rdx (BitVec.ofNat 64 bytes.length)) := by
        have w48 := local_output_store e 48 (by decide) after.mem (BitVec.ofNat 64 bytes.length)
        let m48 := after.mem.writeSize .q (s.regs.rdx + 48) (BitVec.ofNat 64 bytes.length)
        have w0 := local_output_store e 0 (by decide) m48 (rounded (BitVec.ofNat 64 bytes.length))
        simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
        exact (w48.trans w0).trans (local_output_store e 8 (by decide) _ 1)
      have packetFrame : LocalFrame s after.mem v.mem := by
        intro address away
        rw [memImage, zeros_outside, headerFrame address away]
        intro i fit hit
        apply away
        right
        rw [hit, BitVec.add_assoc, ← BitVec.ofNat_add]
        apply event_byte e
        change 56 + bytes.length + i < 1336
        unfold tailPadding at fit
        change bytes.length ≤ 1280 at bounded
        omega
      have afterSaved : SavedWords s after.mem := SavedWords.preserve e childSaved exit.localFrame
      refine ⟨v, _, recvCall trap, trajectory.append render,
        ⟨vp, vl, vf, vsp.trans nSp, vd, ?_, SavedWords.preserve e afterSaved packetFrame⟩, ?_, trajectoryWithin.append packetWithin⟩
      · simpa only [received, bad, if_false, EventImage] using header
      · simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
        omega

inductive TailPlan (socket : Socket) : WaitResult → Type where
  | idle (errno : Val) : TailPlan socket (.idle errno)
  | receive (completion : ReceiveCompletion) (receipt : ReceiveReceipt socket completion) :
      TailPlan socket .ready

def TailPlan.event {socket result} : TailPlan socket result → Event
  | .idle errno => .idle (UInt64.ofBitVec errno)
  | .receive c _ => received .linux ⟨socket, packetCapacity, senderCapacity⟩ c.reply

inductive TailPlan.Effects {socket : Socket} :
    {result : WaitResult} → TailPlan socket result → List Effect → Prop where
  | idle (errno : Val) : (TailPlan.idle (socket := socket) errno).Effects []
  | receive (call : RecvCall) (c : ReceiveCompletion) (receipt : ReceiveReceipt socket c) :
      (TailPlan.receive c receipt).Effects [.receive call c]

theorem TailPlan.Effects.bound {socket result} {tail : TailPlan socket result} {effects : List Effect}
    (shape : tail.Effects effects) : effects.length ≤ 1 := by
  cases shape <;> simp

structure Exchange (socket : Socket) (deadline : UInt64) where
  first : ClockCompletion
  liveClock : ∃ native, first.reply = .time native
  primary : PollCompletion
  finite : PollReceipt ⟨socket, .finite (remaining deadline (observedClock first.reply).encoded)⟩ primary
  waits : WaitPlan socket deadline first primary
  result : TailPlan socket waits.expected

def Exchange.Effects {socket deadline} (native : Exchange socket deadline)
    (actual : List Effect) : Prop :=
  ∃ waiting delivery, native.waits.Effects waiting ∧ native.result.Effects delivery ∧
    actual = waiting ++ delivery

theorem render_tail {g table socket deadline s u} (e : Entry g table socket deadline s)
    (body : BodyState s u) {result : WaitResult} (cursor : result.cursor s u)
    (tail : TailPlan socket result) :
    ∃ v trace effects, Replay s.rip (continuation s) s.regs.rsp u trace effects v ∧ ReadyToReturn s v tail.event ∧ tail.Effects effects ∧ trace.length ≤ 64 ∧ TraceWithin s trace := by
  cases tail with
  | idle errno =>
    obtain ⟨v, trace, run, vp, vl, vf, vs, vd, event, localMem, bound, idleWithin⟩ :=
      finish_idle_event e cursor.1 body.live body.frame body.eventPtr body.stack body.direction errno cursor.2
    exact ⟨v, trace, [], run, ⟨vp, vl, vf, vs, vd, event, SavedWords.preserve e body.saved localMem⟩, .idle errno, by omega, idleWithin⟩
  | receive completion receipt =>
    obtain ⟨v, trace, call, run, event, bound, inside⟩ := receive_and_render e body cursor completion receipt
    exact ⟨v, trace, [.receive call completion], run, event, .receive call completion receipt, bound, inside⟩

def ReturnState (s v : Cpu) (event : Event) : Prop :=
  v.regs.rsp = s.regs.rsp + 8 ∧ v.regs.rax = 0 ∧ v.ms = none ∧
  Frame s v ∧ EventImage s v event ∧ v.flags.df = false ∧
  ∀ k < 6, v.regs.get (Discv5.Bucket.X86_64.spillRegister k) =
    s.regs.get (Discv5.Bucket.X86_64.spillRegister k)

/-- Constructive execution of the candidate under a completed native exchange.
The finite wait or its unarmed continuation can instead remain pending.
This theorem gives the actual returned header, endpoint, payload, and padding
for every completed exchange described by the native receipt. -/
theorem completed_delivery {g table socket deadline s} (e : Entry g table socket deadline s)
    (native : Exchange socket deadline) :
    ∃ v trace effects, Finished s v trace effects ∧
      ReturnState s v native.result.event ∧ native.Effects effects ∧ effects.length ≤ 5 ∧ trace.length ≤ 171 ∧ TraceWithin s trace := by
  obtain ⟨atEvent, _, waitEffects, rwait, b, route, waitShape, waitBound, waitWithin⟩ := wait_path e native.first native.primary native.finite native.waits
  obtain ⟨atReturn, _, tailEffects, rdelivery, result, tailShape, tailBound, tailWithin⟩ := render_tail e b route native.result
  have exit := epilogue_replay e result.resume result.stack result.live result.frame
  have exitWithin := epilogue_within e result.resume result.stack result.live
  obtain ⟨link, sp, status, mem, live, saved⟩ := epilogue_result result.resume result.stack result.live result.saved
  let v := returned s (epilogueState atReturn)
  change v.mem = atReturn.mem at mem
  have stable : Frame s v := by simpa only [Frame, mem] using result.frame
  have delivered : EventImage s v native.result.event := by
    have written := result.written
    cases changeEvent : native.result.event <;> rw [changeEvent] at written
    · simpa only [EventImage, IdleHeader, mem] using written
    · simpa only [EventImage, PacketHeader, mem] using written
  have df := (epilogue_direction result.resume result.stack result.live).trans result.direction
  have bound : ((waitEffects ++ tailEffects) ++ []).length ≤ 5 := by
    simp only [List.length_append, List.length_nil, Nat.add_zero]
    have w := waitShape.bound
    have t := tailShape.bound
    omega
  have effects : native.Effects ((waitEffects ++ tailEffects) ++ []) :=
    ⟨waitEffects, tailEffects, waitShape, tailShape, List.append_nil _⟩
  refine ⟨v, _, _, ⟨(rwait.append rdelivery).append exit, link⟩,
    ⟨sp, status, live, stable, delivered, df, saved⟩, effects, bound, ?_, (waitWithin.append tailWithin).append exitWithin⟩
  simp only [List.length_append, List.length_cons, List.length_nil]
  have popBound : (popTrace (epilogueState atReturn) 6).length = 6 := by simp [popTrace]
  omega

/-- A concrete receipt with a witnessed execution fixes the result of every
finished replay of its exact native effects. -/
theorem completed_delivery_unique {g table socket deadline s} (e : Entry g table socket deadline s)
    (native : Exchange socket deadline) :
    ∃ v trace effects, Finished s v trace effects ∧
      ReturnState s v native.result.event ∧ native.Effects effects ∧ effects.length ≤ 5 ∧ trace.length ≤ 171 ∧ TraceWithin s trace ∧
      ∀ u other, Finished s u other effects → v = u ∧ trace = other := by
  obtain ⟨v, trace, effects, done, returned, nativeEffects, bound, traceBound, inside⟩ := completed_delivery e native
  exact ⟨v, trace, effects, done, returned, nativeEffects, bound, traceBound, inside, fun _ _ other =>
    done.1.unique other.1 done.2 other.2⟩


/-- Every compatible preRun, including a preRun inside a named child, is
bounded by the same instruction trace as the witnessed completed exchange. -/
theorem completed_prefix_bound {g table socket deadline s} (e : Entry g table socket deadline s)
    (native : Exchange socket deadline) :
    ∃ v trace effects, Finished s v trace effects ∧ native.Effects effects ∧
      ∀ mid pre used rest, Prefix s mid pre used → effects = used ++ rest →
        pre.length ≤ 171 ∧ TraceWithin s pre := by
  have outsideClock : continuation s ≠ clockBase s.rip := by
    intro eq
    apply e.returnOutside
    right
    left
    rw [eq]
    simpa only [BitVec.add_zero] using Discv5.Bucket.X86_64.offset_in e.clockCodeValid
      (show 0 < (clockText s.rip).size from by change 0 < 61; decide)
  have outsideEndpoint : continuation s ≠ endpointBase s.rip := by
    intro eq
    apply e.returnOutside
    right
    right
    rw [eq]
    simpa only [BitVec.add_zero] using Discv5.Bucket.X86_64.offset_in e.endpointCodeValid
      (show 0 < (endpointText s.rip).size from
        by change 0 < (Discv5.ShellEndpoint.X86_64.image .linux).length; decide)
  obtain ⟨v, trace, effects, done, _, nativeEffects, _, bound, inside⟩ := completed_delivery e native
  refine ⟨v, trace, effects, done, nativeEffects, ?_⟩
  intro mid pre used rest preRun joined
  obtain ⟨suffix, eq⟩ := preRun.extend_trace done joined outsideClock outsideEndpoint
  rw [eq, List.length_append] at bound
  refine ⟨by omega, ?_⟩
  intro obs listed
  apply inside
  rw [eq, List.mem_append]
  exact .inl listed


theorem received_ne_zero_idle (socket : Socket) (completion : ReceiveCompletion)
    (receipt : ReceiveReceipt socket completion) :
    received .linux ⟨socket, packetCapacity, senderCapacity⟩ completion.reply ≠ .idle 0 := by
  intro misreported
  have valid := receipt.reply
  cases h : completion.reply with
  | oversized p =>
    rw [h] at valid
    cases valid.1
  | transferred p =>
    rw [h, received] at misreported
    cases eq : Discv5.ShellEndpoint.reference p.sender with
    | mk status endpoint =>
      rw [eq] at misreported
      by_cases bad : status = 0
      · simp [bad, unsupportedFamily] at misreported
      · change status ≠ 0#64 at bad
        change (if status = 0#64 then _ else _) = _ at misreported
        rw [if_neg bad] at misreported
        cases misreported
  | failed errno writes =>
    rw [h] at valid misreported
    have neq := valid.1.1
    have eq := Event.idle.inj misreported
    have zero := congrArg UInt64.toNat eq
    have bound := UInt32.toNat_lt_size errno
    simp only [received, UInt64.toNat_ofNat] at zero
    change errno.toNat % UInt64.size = 0 at zero
    rw [Nat.mod_eq_of_lt (by change errno.toNat < 2^64; change errno.toNat < 2^32 at bound; omega)] at zero
    omega

theorem idle_zero_wait {socket result} (tail : TailPlan socket result) (zero : tail.event = .idle 0) :
    result = .idle 0 := by
  cases tail with
  | idle errno =>
    have val := Event.idle.inj zero
    have bits := congrArg UInt64.toBitVec val
    have exactZero : errno = 0 := bits
    subst errno
    rfl
  | receive c receipt =>
    exact (received_ne_zero_idle socket c receipt zero).elim

theorem poll_zero_is_timeout {socket interval c}
    (receipt : PollReceipt ⟨socket, interval⟩ c) (zero : WaitResult.ofPoll c.reply = .idle 0) :
    c.reply = .timedOut := by
  have valid := receipt.reply
  cases h : c.reply with
  | timedOut => rfl
  | signaled bits => rw [h] at zero; cases zero
  | failed errno =>
    rw [h] at zero valid
    have value := congrArg BitVec.toNat (WaitResult.idle.inj zero)
    change errno.toNat % 2^64 = 0 at value
    have width := UInt32.toNat_lt_size errno
    change errno.toNat < 2^32 at width
    rw [Nat.mod_eq_of_lt (by omega)] at value
    have positive := valid.1
    omega

def WaitPlan.secondClock {socket deadline first primary} :
    WaitPlan socket deadline first primary → Option ClockCompletion
  | .terminal _ => none
  | .confirm _ _ c _ _ | .fallback _ _ c _ _ _ _ => some c

/-- A zero-errno idle event has a genuine clock sample at or beyond the
original uint64 deadline. Socket errors and kernel timer saturation cannot
masquerade as expiry. -/
theorem Exchange.zeroIdleReached {socket deadline} (native : Exchange socket deadline)
    (zero : native.result.event = .idle 0) :
    ∃ clock : ClockCompletion, ∃ value,
      clock.reply = .time value ∧
      deadline.toNat ≤ (observedClock clock.reply).encoded.toNat ∧
      (clock = native.first ∨ native.waits.secondClock = some clock) := by
  have reachedWait := idle_zero_wait native.result zero
  generalize planEq : native.waits = plan at reachedWait
  cases plan with
  | terminal done =>
    have timed := poll_zero_is_timeout native.finite reachedWait
    have fits := done timed
    obtain ⟨value, sample⟩ := native.liveClock
    refine ⟨native.first, value, sample, ?_, .inl rfl⟩
    unfold remaining at fits
    omega
  | confirm positive expired second receipt reached =>
    obtain ⟨sampledFirst, sampledSecond, _, observed, _, _⟩ := receipt.reads
    have secondSample : ∃ value, second.reply = .time value := by
      cases named : second.reply with
      | time value => exact ⟨value, rfl⟩
      | error errno positive bounded =>
        rw [named] at observed
        cases observed
    obtain ⟨value, valid⟩ := secondSample
    refine ⟨second, value, valid, reached, .inr ?_⟩
    rfl
  | fallback positive expired second receipt ahead following nativeFollowing =>
    exact (valid_unarmed_reply nativeFollowing (poll_zero_is_timeout nativeFollowing reachedWait)).elim

end Discv5.ShellReceive.X86_64.Linux
