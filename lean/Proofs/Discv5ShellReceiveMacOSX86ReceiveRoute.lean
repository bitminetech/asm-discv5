import Proofs.Discv5ShellReceiveMacOSX86Sender
import Proofs.Discv5ShellReceiveMacOSX86Poll
import Proofs.Discv5ShellReceiveMacOSX86ReceiveArgs

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.ShellReceive (ReceiveRequest Datagram)

def nativeSign : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩, ⟨.jcc .s 73, 2⟩]

def senderArguments : List Instr :=
  [⟨.mov .q (.reg .r14) (.reg .rax), 3⟩,
   ⟨.lea .q .rdi (atStack 16), 5⟩,
   ⟨.lea .q .rsi {base := some .r12, disp := 16}, 5⟩]

def senderStatus : List Instr :=
  [⟨.mov .d (.reg .r13) (.imm 47), 6⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .e 52, 2⟩]

theorem sender_route_image :
    ((linkedSites.drop 154).take 5).map Prod.snd = nativeSign ++ senderArguments ∧
    ((linkedSites.drop 160).take 3).map Prod.snd = senderStatus := by
  decide +kernel

theorem result_sign64 (s : Cpu) : Cc.s.eval (testRet s .q .rax 3).flags = s.regs.rax.msb := by
  simp [testRet, Regs.get, Cc.eval, Flags.logic, Flags.fromResult, Value.msb,
    Value.trunc, Size.mask, Size.signBit, BitVec.msb, BitVec.getMsbD]

theorem native_sign_execution (s : Cpu) (live : s.ms = none)
    (landing : canonical ((s.rip + 3) + 2 + 73) = true) :
    nativeSign.foldl (fun t ins => step ins t) s =
      (testRet s .q .rax 3).setRip (if s.regs.rax.msb then s.rip + 78 else s.rip + 5) := by
  simp only [nativeSign, List.foldl_cons, List.foldl_nil]
  rw [test_retired _ _ _ _ live]
  rw [step_jcc (s := testRet s .q .rax 3) (len := 2) .s 73 live (fun _ => landing), result_sign64]
  cases s.regs.rax.msb <;> simp [testRet, Cpu.setRip, BitVec.add_assoc, BitVec.reduceAdd]

theorem sender_arguments_execution (s : Cpu) (live : s.ms = none) :
    let out := senderArguments.foldl (fun t ins => step ins t) s
    out.rip = s.rip + 13 ∧ out.mem = s.mem ∧ out.ms = none ∧ out.regs.rsp = s.regs.rsp ∧
      out.regs.rdi = s.regs.rsp + 16 ∧ out.regs.rsi = s.regs.r12 + 16 ∧
      out.regs.r14 = s.regs.rax ∧ out.regs.r12 = s.regs.r12 := by
  simp only [senderArguments, List.foldl_cons, List.foldl_nil]
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Value.writeView, wellFormed2, Operand.isMem, Regs.get, Regs.set,
    atStack, Ea.offset, Value.trunc, Size.mask, BitVec.add_assoc, BitVec.reduceAdd]
  exact BitVec.and_allOnes

theorem receive_transfer_sign {req : ReceiveRequest} (reply : NativeReceive req)
    (packet : Datagram) (transferred : reply.reply = .transferred packet)
    (capacity : req.capacity = 1280) :
    reply.value.msb = false := by
  unfold NativeReceive.value
  rw [transferred, capacity]
  apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
  have bound : min 1280 packet.bytes.length ≤ 1280 := Nat.min_le_left ..
  change 2 * (min 1280 packet.bytes.length % 2^64) < 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem receive_error_sign {req : ReceiveRequest} (reply : NativeReceive req)
    (errno : UInt32) {writes} (failed : reply.reply = .failed errno writes) :
    reply.value.msb = true := by
  unfold NativeReceive.value
  rw [failed]
  change (-1 : Val).msb = true
  decide +kernel

theorem sender_status_zero (s : Cpu) :
    Cc.e.eval (testRet s .q .rax 3).flags = decide (s.regs.rax = 0) := by
  have masked : ∀ x : Val, x &&& 0xffffffffffffffff#64 = x := fun _ => BitVec.and_allOnes
  simp [testRet, Regs.get, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero,
    Value.trunc, Size.mask, masked]
  exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])

def setUnsupported (s : Cpu) : Cpu := (s.setReg .d .r13 47).setRip (s.rip + 6)

theorem sender_status_execution (s : Cpu) (live : s.ms = none)
    (landing : canonical (s.rip + 6 + 3 + 2 + 52) = true) :
    senderStatus.foldl (fun t ins => step ins t) s =
      (testRet (setUnsupported s) .q .rax 3).setRip (if s.regs.rax = 0 then s.rip + 63 else s.rip + 11) := by
  have first : step senderStatus[0] s = setUnsupported s := by
    simp [senderStatus, setUnsupported, step, Cpu.stopped, live, Cpu.writeOperand, Cpu.readOperand,
      wellFormed2, Operand.isMem]
    rfl
  change step senderStatus[2] (step senderStatus[1] (step senderStatus[0] s)) = _
  rw [first]
  have nextLive : (setUnsupported s).ms = none := live
  change step ⟨.jcc .e 52, 2⟩
    (step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (setUnsupported s)) = _
  rw [test_retired _ _ _ _ nextLive]
  rw [step_jcc (s := testRet (setUnsupported s) .q .rax 3) (len := 2) .e 52 nextLive
    (fun _ => landing), sender_status_zero]
  have source : (setUnsupported s).regs.rax = s.regs.rax := rfl
  rw [source]
  by_cases x : s.regs.rax = 0 <;>
    simp [x, testRet, setUnsupported, Cpu.setRip, BitVec.add_assoc, BitVec.reduceAdd]

theorem sender_away_from_return_slot (sp : Val) :
    ∀ n < 24, ∀ k < 8, sp + 16 + BitVec.ofNat 64 n ≠ sp - 8 + BitVec.ofNat 64 k := by
  intro n hn k hk same
  have equality := congrArg (fun x : Val => x - sp) same
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc] at equality
  have cancel (a b : Val) : sp + (a + (b + -sp)) = a + b := by
    calc
      sp + (a + (b + -sp)) = (sp + -sp) + (a + b) := by ac_rfl
      _ = a + b := by rw [← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]
  rw [cancel, cancel] at equality
  have numeric := congrArg BitVec.toNat equality
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at numeric
  change (16 + n % 2^64) % 2^64 = (18446744073709551608 + k % 2^64) % 2^64 at numeric
  rw [Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.mod_eq_of_lt (by omega : k < 2^64),
    Nat.mod_eq_of_lt (by omega : 16 + n < 2^64),
    Nat.mod_eq_of_lt (by omega : 18446744073709551608 + k < 2^64)] at numeric
  omega

def senderCallState (s : Cpu) : Cpu :=
  senderArguments.foldl (fun t ins => step ins t) ((testRet s .q .rax 3).setRip (s.rip + 5))

theorem sender_call_state (s : Cpu) (live : s.ms = none) :
    let out := senderCallState s
    out.rip = s.rip + 18 ∧ out.mem = s.mem ∧ out.ms = none ∧ out.regs.rsp = s.regs.rsp ∧
      out.regs.rdi = s.regs.rsp + 16 ∧ out.regs.rsi = s.regs.r12 + 16 ∧
      out.regs.r14 = s.regs.rax ∧ out.regs.r12 = s.regs.r12 := by
  have args := sender_arguments_execution ((testRet s .q .rax 3).setRip (s.rip + 5)) live
  simpa [senderCallState, testRet, Cpu.setRip, BitVec.add_assoc, BitVec.reduceAdd] using args

set_option maxRecDepth 4096 in
theorem sign_dispatch {base stop : Val} {s : Cpu}
    (live : s.ms = none) (image : loaded s.mem base linkedBody)
    (pc : s.rip = pcAt base 154)
    (before : pcAt base 154 ≠ stop) (during : pcAt base 155 ≠ stop)
    (landing : canonical (s.rip + 3 + 2 + 73) = true) :
    ∃ trace, trace.length = 2 ∧ Segment base stop s trace
      ((testRet s .q .rax 3).setRip (if s.regs.rax.msb then s.rip + 78 else s.rip + 5)) := by
  let middle := step (instruction 154) s
  have first : middle = testRet s .q .rax 3 := by
    unfold middle
    rw [show instruction 154 = nativeSign[0] by decide +kernel]
    exact test_retired s .q .rax 3 live
  have middlePC : middle.rip = pcAt base 155 := by
    rw [first]
    change s.rip + 3 = _
    rw [pc]
    change base + 788#64 + 3#64 = base + 791#64
    simp [BitVec.add_assoc, BitVec.reduceAdd]
  have middleMem : middle.mem = s.mem := by rw [first]; rfl
  have middleLive : middle.ms = none := by rw [first]; exact live
  have start := actual_step live (pc ▸ before) image 154 pc
  have next := actual_step (s := middle) middleLive (middlePC ▸ during) (middleMem ▸ image) 155 middlePC
  have result := native_sign_execution s live landing
  have destination : step (instruction 155) middle = _ := result
  exact ⟨_, rfl, destination ▸ start.append next⟩

theorem native_sign_segment {base stop : Val} {s : Cpu}
    (live : s.ms = none) (image : loaded s.mem base linkedBody)
    (pc : s.rip = pcAt base 154)
    (before : pcAt base 154 ≠ stop) (during : pcAt base 155 ≠ stop)
    (landing : canonical (s.rip + 3 + 2 + 73) = true)
    (positive : s.regs.rax.msb = false) :
    ∃ trace, trace.length = 2 ∧ Segment base stop s trace
      ((testRet s .q .rax 3).setRip (s.rip + 5)) := by
  simpa only [positive, Bool.false_eq_true, if_false] using
    sign_dispatch live image pc before during landing

theorem negative_result_segment {base stop : Val} {s : Cpu}
    (live : s.ms = none) (image : loaded s.mem base linkedBody)
    (pc : s.rip = pcAt base 154)
    (before : pcAt base 154 ≠ stop) (during : pcAt base 155 ≠ stop)
    (target : canonical (base + 866) = true)
    (negative : s.regs.rax.msb = true) :
    ∃ trace, trace.length = 2 ∧ Segment base stop s trace
      ((testRet s .q .rax 3).setRip (base + 866)) := by
  have here : s.rip = base + 788 := pc
  have location : s.rip + 78 = base + 866 := by rw [here, BitVec.add_assoc]; rfl
  have landing : canonical (s.rip + 3 + 2 + 73) = true := by
    simp only [here, BitVec.add_assoc, BitVec.reduceAdd]
    exact target
  simpa only [negative, if_true, location] using sign_dispatch live image pc before during landing

set_option maxRecDepth 4096 in
theorem sender_arguments_segment {base stop : Val} {s : Cpu}
    (live : s.ms = none) (image : loaded s.mem base linkedBody)
    (pc : s.rip = pcAt base 156)
    (away₀ : pcAt base 156 ≠ stop) (away₁ : pcAt base 157 ≠ stop)
    (away₂ : pcAt base 158 ≠ stop) :
    ∃ trace, trace.length = 3 ∧
      Segment base stop s trace (senderArguments.foldl (fun t ins => step ins t) s) := by
  let mid := step (instruction 156) s
  let last := step (instruction 157) mid
  have move := show instruction 156 = senderArguments[0] by decide +kernel
  have lea₁ := show instruction 157 = senderArguments[1] by decide +kernel
  have lea₂ := show instruction 158 = senderArguments[2] by decide +kernel
  have moveResult : mid = (s.setReg .q .r14 (s.getReg .q .rax)).setRip (s.rip + 3) := by
    unfold mid
    rw [move]
    simp [senderArguments, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
      wellFormed2, Operand.isMem]
  have midPC : mid.rip = pcAt base 157 := by
    rw [moveResult]
    change s.rip + 3 = _
    rw [pc]
    change base + 793#64 + 3#64 = base + 796#64
    simp [BitVec.add_assoc, BitVec.reduceAdd]
  have midMem : mid.mem = s.mem := by rw [moveResult]; rfl
  have midLive : mid.ms = none := by rw [moveResult]; exact live
  have leaResult : last = (mid.setReg .q .rdi (mid.regs.rsp + 16)).setRip (mid.rip + 5) := by
    unfold last
    rw [lea₁]
    simp [senderArguments, step, Cpu.stopped, midLive, atStack, Ea.offset, Regs.get]
  have lastPC : last.rip = pcAt base 158 := by
    rw [leaResult]
    change mid.rip + 5 = _
    rw [midPC]
    change base + 796#64 + 5#64 = base + 801#64
    simp [BitVec.add_assoc, BitVec.reduceAdd]
  have lastMem : last.mem = s.mem := by rw [leaResult]; exact midMem
  have lastLive : last.ms = none := by rw [leaResult]; exact midLive
  have initial := actual_step live (pc ▸ away₀) image 156 pc
  have next := actual_step (s := mid) midLive (midPC ▸ away₁) (midMem ▸ image) 157 midPC
  have final := actual_step (s := last) lastLive (lastPC ▸ away₂) (lastMem ▸ image) 158 lastPC
  have run := (initial.append next).append final
  have finished : step (instruction 158) last =
      senderArguments.foldl (fun t ins => step ins t) s := by
    simp only [last, mid, move, lea₁, lea₂]
    rfl
  exact ⟨_, rfl, finished ▸ run⟩

open Discv5.ShellEndpoint (reference)
open Discv5.ShellEndpoint.X86_64 (Entry Completed EventGranted Frame Preserved readEndpoint output)
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (call_effect)

set_option maxRecDepth 4096 in
theorem transferred_endpoint_segment {base stop : Val} {req : ReceiveRequest}
    {nativeState s : Cpu} {reply : NativeReceive req}
    (sender : SenderReceipt nativeState reply) (packet : Datagram)
    (transferred : reply.reply = .transferred packet) (capacity : req.capacity = 1280)
    (nativeValue : s.regs.rax = reply.value) (nativeMemory : s.mem = reply.memory nativeState)
    (pointer : s.regs.rsp + 16 = nativeState.regs.r8)
    (image : loaded s.mem base linkedBody) (live : s.ms = none) (pc : s.rip = pcAt base 154)
    (away : ∀ i : Slot, 154 ≤ i.val → i.val ≤ 159 → pcAt base i ≠ stop)
    (branchCanonical : canonical (s.rip + 3 + 2 + 73) = true)
    (childCanonical : canonical (LocalCall.target base .endpoint) = true)
    (g : Grants) (entry : Entry .macos g (step (instruction LocalCall.endpoint.slot) (senderCallState s))) :
    let call := senderCallState s
    let child := step (instruction LocalCall.endpoint.slot) call
    ∃ t front suffix,
      Segment base stop s front child ∧ front.length = 6 ∧
      Completed .macos (LocalCall.target base .endpoint) (LocalCall.link base .endpoint) child suffix t ∧
      (∀ obs ∈ suffix, EventGranted .macos g child obs) ∧ suffix.length ≤ 28 ∧
      t.rip = LocalCall.link base .endpoint ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = (reference packet.sender).1 ∧
      readEndpoint t.mem (s.regs.r12 + 16) = (reference packet.sender).2 ∧
      Frame child t.mem ∧ Preserved child t ∧ t.regs.r14 = reply.value ∧ t.regs.r12 = s.regs.r12 := by
  let afterSign := (testRet s .q .rax 3).setRip (s.rip + 5)
  obtain ⟨signTrace, signCount, sign⟩ := native_sign_segment live image pc
    (away 154 (by decide) (by decide)) (away 155 (by decide) (by decide)) branchCanonical
    ((congrArg BitVec.msb nativeValue).trans (receive_transfer_sign reply packet transferred capacity))
  have nextPC : afterSign.rip = pcAt base 156 := by
    change s.rip + 5 = _
    rw [pc]
    change base + 788#64 + 5#64 = base + 793#64
    simp [BitVec.add_assoc, BitVec.reduceAdd]
  obtain ⟨argumentTrace, argumentCount, arguments⟩ := sender_arguments_segment (s := afterSign)
    live image nextPC (away 156 (by decide) (by decide)) (away 157 (by decide) (by decide))
    (away 158 (by decide) (by decide))
  let call := senderCallState s
  obtain ⟨delta, memory, running, sp, arg₀, arg₁, length, event⟩ := sender_call_state s live
  have callPC : call.rip = pcAt base LocalCall.endpoint.slot := by
    change (senderCallState s).rip = _
    rw [delta, pc]
    change base + 788#64 + 18#64 = base + 806#64
    simp [BitVec.add_assoc, BitVec.reduceAdd]
  obtain ⟨t, suffix, caller, child, grants, bound, continued, stack, status, address, frame, abi⟩ :=
    actual_received_sender sender packet transferred base stop call g callPC running
      (callPC ▸ away 159 (by decide) (by decide)) childCanonical (memory ▸ image) entry
      (arg₀.trans pointer) (fun _ _ => by rw [memory, nativeMemory])
      (fun n hn k hk => by rw [arg₀, sp]; exact sender_away_from_return_slot s.regs.rsp n hn k hk)
  have raw := call_effect call LocalCall.endpoint.displacement running (by
    rwa [callPC, local_call_target])
  have same14 : (step (instruction LocalCall.endpoint.slot) call).regs.r14 = call.regs.r14 := by
    rw [(local_call_encoded .endpoint).1, raw]
    rfl
  have same12 : (step (instruction LocalCall.endpoint.slot) call).regs.r12 = call.regs.r12 := by
    rw [(local_call_encoded .endpoint).1, raw]
    rfl
  refine ⟨t, _, suffix, (sign.append arguments).append caller, ?_, child, grants, bound, continued,
    stack.trans sp, status, ?_, frame, abi, ?_, ?_⟩
  · rw [List.length_append, List.length_append, signCount, argumentCount]
    rfl
  · exact (congrArg (readEndpoint t.mem) arg₁.symm).trans address
  · exact (abi.2.2.2 .r14 (by simp)).trans (same14.trans (length.trans nativeValue))
  · exact (abi.2.2.2 .r12 (by simp)).trans (same12.trans event)

end Discv5.ShellReceive.MacOS.X86_64
