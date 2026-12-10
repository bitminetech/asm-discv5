import Proofs.Discv5ShellSendX86_64LinuxChild
import Proofs.Discv5ShellSendX86_64LinuxStatus

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint Layout sockaddr)
open Discv5.ShellSockaddr.X86_64 (shift_span)

set_option maxRecDepth 4000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

structure Prepared (s v : Cpu) : Prop where
  live : v.ms = none
  frame : Frame s v
  stack : v.regs.rsp = sockaddrAddress s
  context : v.regs.rbx = s.regs.rdi
  action : v.regs.rbp = s.regs.rsi
  event : v.regs.r12 = s.regs.rdx

theorem child_prepared {g : Grants} {table socket endpoint payload s v trace}
    (e : Entry g table socket (.send endpoint payload) s)
    (run : Discv5.ShellSockaddr.X86_64.Completed .linux (childBase s.rip) (s.rip + 81)
      (childEntry s) trace v) : Prepared s v ∧ v.rip = s.rip + 81 := by
  have checked := X86_64.Linux.discv5_shell_sockaddr.equal
  have entry := sockaddr_checks e
  rw [← child_continuation] at run
  have abi := checked.abi g (childEntry s) v trace entry run
  have mem := (checked.memorySafety g (childEntry s) v trace entry run).2
  have outIn := (child_stack_extents e).2.2.2.1
  have framed : Frame s v := by
    intro a outside
    rw [mem a (fun inside => outside (.inl (outIn _ inside))), child_frame e _ outside]
  have stack : v.regs.rsp = sockaddrAddress s := by
    rw [abi.2.2.1, child_stack, sockaddrAddress, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨⟨abi.1, framed, stack, ?_, ?_, ?_⟩, abi.2.1.trans (child_continuation s)⟩
  · exact abi.2.2.2 .rbx (by simp)
  · exact abi.2.2.2 .rbp (by simp)
  · exact abi.2.2.2 .r12 (by simp)

def setFamilyError (v : Cpu) : Cpu :=
  {v with regs := {v.regs with r13 := 97}, rip := v.rip + 6}

def testDestination (v : Cpu) : Cpu :=
  let u := setFamilyError v
  {u with
    flags := Flags.logic .q v.regs.rax (v.oracle.bits v.oracle.cursor) v.flags
    oracle := {v.oracle with cursor := v.oracle.cursor + 1}
    rip := u.rip + 3}

def routeDestination (v : Cpu) : Cpu :=
  let u := testDestination v
  u.setRip (u.rip + 2 + (if v.regs.rax = 0#64 then 43 else 0))

theorem destination_step {g : Grants} {table socket action s v}
    (e : Entry g table socket action s) (c : SendCompletion) (prep : Prepared s v)
    (pc : v.rip = s.rip + 81) :
    ∃ trace, Replay c s.rip (continuation s) v trace [] (routeDestination v) ∧ trace.length = 3 ∧ trace = destinationTrace s := by
  have live1 : (setFamilyError v).ms = none := prep.live
  have live2 : (testDestination v).ms = none := prep.live
  have setErr : step ⟨.mov .d (.reg .r13) (.imm 97), 6⟩ v = setFamilyError v := by
    rw [step_mov_reg_imm .d .r13 97 prep.live]
    simp [setFamilyError, Regs.set, Value.writeView, Value.trunc, Size.mask]
  have test : step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (setFamilyError v) = testDestination v := by
    rw [step_test_reg_reg .q .rax .rax live1]
    simp [setFamilyError, testDestination, Cpu.getReg, Regs.get, Value.trunc_q]
  have position : (testDestination v).rip + 2#64 + 43#64 = pcAt s.rip ⟨36, by decide⟩ := by
    simp [testDestination, setFamilyError, pc, BitVec.add_assoc]
    rfl
  have target : canonical ((testDestination v).rip + 2#64 + 43#64) = true := by
    rw [position]
    exact canonical_site e ⟨36, by decide⟩
  have condition : Cc.e.eval (testDestination v).flags = decide (v.regs.rax = 0#64) := by
    simp [testDestination, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, beq_iff_eq]
    by_cases h : v.regs.rax = 0#64 <;> simp [beq_iff_eq, h]
  have branch : step ⟨.jcc .e 43, 2⟩ (testDestination v) = routeDestination v := by
    rw [step_jcc .e 43 live2 (fun _ => target), condition]
    by_cases h : v.regs.rax = 0#64 <;> simp [h, routeDestination, Cpu.setRip]
  have at1 : (setFamilyError v).rip = pcAt s.rip ⟨21, by decide⟩ := by
    simp [setFamilyError, pc, BitVec.add_assoc]
    rfl
  have at2 : (testDestination v).rip = pcAt s.rip ⟨22, by decide⟩ := by
    simp [testDestination, setFamilyError, pc, BitVec.add_assoc]
    rfl
  have a := userStep e c ⟨20, by decide⟩ _ rfl prep.live prep.frame pc setErr
  have b := userStep e c ⟨21, by decide⟩ _ rfl live1 prep.frame at1 test
  have d := userStep e c ⟨22, by decide⟩ _ rfl live2 prep.frame at2 branch
  refine ⟨_, a.append (b.append d), rfl, ?_⟩
  simp [observe, destinationTrace, plain, ordinaryAt, pc, at1, at2, pcAt, linuxOffsets]

def datagramLayout (socket : Socket) (endpoint : UDPEndpoint) : Layout :=
  sockaddr .linux socket.family endpoint

theorem child_layout {g : Grants} {table socket endpoint payload s v trace}
    (e : Entry g table socket (.send endpoint payload) s)
    (run : Discv5.ShellSockaddr.X86_64.Completed .linux (childBase s.rip) (s.rip + 81)
      (childEntry s) trace v) :
    v.regs.rax = BitVec.ofNat 64 (datagramLayout socket endpoint).length ∧
    ∀ i < 32, v.mem.read (sockaddrAddress s + BitVec.ofNat 64 i) =
      ((datagramLayout socket endpoint).byte i).toBitVec := by
  rw [← child_continuation] at run
  have result := X86_64.Linux.discv5_shell_sockaddr.equal.reference g (childEntry s) v trace endpoint
    (sockaddr_checks e) (child_formation e) run
  have familyValue : (childEntry s).regs.rsi = socket.family.toBitVec :=
    child_family.trans e.socketEncoding.2
  unfold Discv5.ShellSockaddr.X86_64.Result at result
  simpa [datagramLayout, Discv5.ShellSockaddr.X86_64.family, Discv5.ShellSockaddr.X86_64.output,
    Discv5.ShellSockaddr.X86_64.profileABI, familyValue, child_pointer] using result

theorem sockaddr_length_cases (socket : Socket) (endpoint : UDPEndpoint) :
    (datagramLayout socket endpoint).length = 0 ∨
    (datagramLayout socket endpoint).length = 16 ∨
    (datagramLayout socket endpoint).length = 28 := by
  cases endpoint with
  | ipv4 ep p =>
    simp only [datagramLayout, sockaddr]
    split
    · simp [Discv5.ShellSockaddr.encoded]
    · split <;> simp [Discv5.ShellSockaddr.encoded]
  | ipv6 ep p =>
    simp only [datagramLayout, sockaddr]
    split <;> simp [Discv5.ShellSockaddr.encoded]

theorem payload_bytes {g : Grants} {table socket endpoint payload s v}
    (e : Entry g table socket (.send endpoint payload) s) (prep : Prepared s v) :
    readBytes v.mem (s.regs.rsi + 56) payload.length = payload := by
  have valid := e.regionsValid (actionRegion s (.send endpoint payload)) (by simp)
  have source := e.actionEncoding.2.2.2
  refine Eq.trans ?_ source
  unfold readBytes
  apply List.map_congr_left
  intro i fit
  have inside : (actionRegion s (.send endpoint payload)).Contains
      (s.regs.rsi + 56#64 + BitVec.ofNat 64 i) :=
    shift_span valid (off := 56) (width := payload.length) (Nat.le_refl _) i (List.mem_range.mp fit)
  exact congrArg UInt8.ofBitVec (prep.frame _ (reads_outside e _ (.inr (.inr inside))))

theorem destination_bytes {socket : Socket} {endpoint : UDPEndpoint} {s v : Cpu}
    (readback : ∀ i < 32, v.mem.read (sockaddrAddress s + BitVec.ofNat 64 i) =
      ((datagramLayout socket endpoint).byte i).toBitVec) :
    readBytes v.mem (sockaddrAddress s) (datagramLayout socket endpoint).length =
      (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte := by
  unfold readBytes
  apply List.map_congr_left
  intro i fit
  have lengthBound := sockaddr_length_cases socket endpoint
  have iBound := List.mem_range.mp fit
  have byte : i < 32 := by omega
  rw [readback i byte]

end Discv5.ShellSend.X86_64.Linux
