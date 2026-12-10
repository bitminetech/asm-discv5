import Proofs.Discv5ShellSendX86_64LinuxPrepare
import Equal.Discv5ShellSockaddrX86_64Linux

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr.X86_64 (shift_span)
open Discv5.Bucket.X86_64 (call_effect read_write_word)

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def endpointArg (s : Cpu) : Cpu :=
  let u := startingBranch s
  {u with regs := {u.regs with rdi := s.regs.rsi + 16}, rip := s.rip + 69}

def familyArg (s : Cpu) : Cpu :=
  let u := endpointArg s
  {u with
    regs := {u.regs with rsi := s.mem.readSize .q (s.regs.rdi + 8)}
    rip := s.rip + 73}

def sockaddrArgs (s : Cpu) : Cpu :=
  let u := familyArg s
  {u with regs := {u.regs with rdx := sockaddrAddress s}, rip := s.rip + 76}

def childEntry (s : Cpu) : Cpu :=
  let u := sockaddrArgs s
  {u with
    regs := {u.regs with rsp := s.regs.rsp - 192}
    mem := u.mem.writeSize .q (s.regs.rsp - 192) (s.rip + 81)
    rip := childBase s.rip}

theorem child_stack {s : Cpu} : (childEntry s).regs.rsp = s.regs.rsp - 192 := rfl

theorem child_pointer {s : Cpu} : (childEntry s).regs.rdx = sockaddrAddress s := rfl

theorem child_input {s : Cpu} : (childEntry s).regs.rdi = s.regs.rsi + 16 := rfl

theorem child_family {s : Cpu} : (childEntry s).regs.rsi = s.mem.readSize .q (s.regs.rdi + 8) := rfl

theorem child_site {s : Cpu} : (childEntry s).rip = childBase s.rip := rfl

theorem child_continuation (s : Cpu) :
    Discv5.ShellSockaddr.X86_64.continuation (childEntry s) = s.rip + 81 := by
  exact read_write_word _ _ _

theorem child_frame {g : Grants} {table socket action s}
    (e : Entry g table socket action s) : Frame s (childEntry s) := by
  have pre : Frame s (sockaddrArgs s) := afterEvent_frame e 3 (by decide)
  apply write_word_frame pre
  intro i h
  have slot := stack_span e (n := 192) (off := 0) (i := i) (by decide) (by omega)
  exact .inl (by simpa only [BitVec.add_zero] using slot)

theorem child_call_delta (base : Val) :
    base + 76#64 + 5#64 + (-865#64) = childBase base := by
  unfold childBase
  change base + 76#64 + 5#64 + (-865#64) = base - 784#64
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem call_setup {g : Grants} {table socket endpoint payload s}
    (e : Entry g table socket (.send endpoint payload) s) (c : SendCompletion) :
    ∃ trace, Replay c s.rip (continuation s) (startingBranch s) trace [] (childEntry s) ∧
      trace.length = 4 ∧ trace = callTrace s := by
  have live0 : (startingBranch s).ms = none := e.live
  have live1 : (endpointArg s).ms = none := e.live
  have live2 : (familyArg s).ms = none := e.live
  have live3 : (sockaddrArgs s).ms = none := e.live
  have stable := afterEvent_frame e 3 (by decide)
  have sendKind : actionKind s = 1#64 := e.actionEncoding.1
  let endpointEA : Ea := {base := some .rbp, disp := 16}
  let familyEA : Ea := {base := some .rbx, disp := 8}
  have endpointExec : step ⟨.lea .q .rdi endpointEA, 4⟩ (startingBranch s) = endpointArg s := by
    rw [step_lea .q .rdi endpointEA live0 rfl]
    simp [endpointArg, startingBranch, afterKindTest, Cpu.setRip, sendKind, endpointEA, Ea.offset,
      Regs.get, Regs.set, Value.writeView, moveArgs, afterErrorDefault, afterEvent, BitVec.add_assoc]
  have familyExec : step ⟨.mov .q (.reg .rsi) (.mem familyEA), 4⟩ (endpointArg s) = familyArg s := by
    have stableWord := context_word e (t := endpointArg s) stable 8 (by decide)
    rw [step_mov_reg_mem .q .rsi familyEA live1 rfl]
    have saved : (endpointArg s).regs.get .rbx = s.regs.rdi := rfl
    have ea : familyEA.addr (endpointArg s) ((endpointArg s).rip + 4#64) = s.regs.rdi + 8#64 := by
      simp [familyEA, Ea.addr, Ea.offset, saved]
    rw [ea, stableWord, Value.writeView_q]
    simp [familyArg, endpointArg, Regs.set, BitVec.add_assoc]
  have sockaddrExec : step ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩ (familyArg s) = sockaddrArgs s := by
    rw [step_mov_reg_reg .q .rdx .rsp live2]
    simp [sockaddrArgs, familyArg, endpointArg, startingBranch, afterKindTest, afterEvent, allocate,
      moveArgs, afterErrorDefault, Cpu.setRip, Regs.set, Regs.get, Cpu.getReg, Value.writeView,
      Value.trunc_q, BitVec.add_assoc]
  have target : canonical ((sockaddrArgs s).rip + 5#64 + (-865#64)) = true := by
    change canonical (s.rip + 76#64 + 5#64 + (-865#64)) = true
    rw [child_call_delta]
    apply (e.codeGrant _ (.inr ?_)).2
    simpa only [BitVec.add_zero] using
      Discv5.ENREndpoint.X86_64.region_offset _ e.childCodeValid 0 (by change 0 < 135; decide)
  have callExec : step ⟨.call (.rel (-865#64)), 5⟩ (sockaddrArgs s) = childEntry s := by
    rw [call_effect _ _ live3 target]
    change ((sockaddrArgs s).push .q (s.rip + 76#64 + 5#64)).setRip
      (s.rip + 76#64 + 5#64 + (-865#64)) = _
    rw [child_call_delta, BitVec.add_assoc]
    have stack : (sockaddrArgs s).regs.rsp - 8#64 = s.regs.rsp - 192#64 := by
      change s.regs.rsp - 184#64 - 8#64 = s.regs.rsp - 192#64
      rw [BitVec.sub_sub]
      rfl
    simp [childEntry, Cpu.push, Cpu.setRip, Cpu.writeMem, Cpu.setReg, Regs.set, stack, Regs.get]
  have startPC : (startingBranch s).rip = pcAt s.rip ⟨16, by decide⟩ := by
    simp [startingBranch, Cpu.setRip, sendKind]
    rfl
  have a := userStep e c ⟨16, by decide⟩ ⟨.lea .q .rdi endpointEA, 4⟩ rfl live0 stable startPC endpointExec
  have b := userStep e c ⟨17, by decide⟩ ⟨.mov .q (.reg .rsi) (.mem familyEA), 4⟩ rfl live1 stable rfl familyExec
  have d := userStep e c ⟨18, by decide⟩ _ rfl live2 stable rfl sockaddrExec
  have f := userStep e c ⟨19, by decide⟩ _ rfl live3 stable rfl callExec
  refine ⟨_, a.append (b.append (d.append f)), rfl, ?_⟩
  have saved : (endpointArg s).regs.get .rbx = s.regs.rdi := rfl
  have stack : (sockaddrArgs s).regs.rsp - 8 = s.regs.rsp - 192 := by
    change s.regs.rsp - 184#64 - 8#64 = s.regs.rsp - 192#64
    rw [BitVec.sub_sub]
    rfl
  simp [observe, callTrace, ordinaryAt, endpointEA, familyEA, Ea.addr, Ea.offset,
    startPC, pcAt, linuxOffsets]
  exact ⟨⟨rfl, saved⟩, rfl, rfl, stack⟩

theorem child_input_extent {g : Grants} {table socket endpoint payload s}
    (e : Entry g table socket (.send endpoint payload) s) :
    (Discv5.ShellSockaddr.X86_64.inputRegion (childEntry s)).Valid ∧
    ∀ a, (Discv5.ShellSockaddr.X86_64.inputRegion (childEntry s)).Contains a →
      (actionRegion s (.send endpoint payload)).Contains a := by
  have actionValid := e.regionsValid (actionRegion s (.send endpoint payload)) (by simp)
  have span := shift_span (r := actionRegion s (.send endpoint payload)) actionValid
    (off := 16) (width := 32) (by simp [actionRegion]; omega) 0 (by decide)
  have start : (s.regs.rsi + 16#64).toNat = s.regs.rsi.toNat + 16 := by
    change s.regs.rsi.toNat + (56 + payload.length) ≤ 2^64 at actionValid
    rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  change (s.regs.rsi + 16#64).toNat + 32 ≤ 2^64 ∧
    ∀ a : Val, (s.regs.rsi + 16#64).toNat ≤ a.toNat ∧
      a.toNat < (s.regs.rsi + 16#64).toNat + 32 →
    s.regs.rsi.toNat ≤ a.toNat ∧ a.toNat < s.regs.rsi.toNat + (56 + payload.length)
  change s.regs.rsi.toNat + (56 + payload.length) ≤ 2^64 at actionValid
  rw [start]
  constructor
  · omega
  · intro a bounds
    omega

theorem child_stack_extents {g : Grants} {table socket action s}
    (e : Entry g table socket action s) :
    (Discv5.ShellSockaddr.X86_64.returnSlot (childEntry s)).Valid ∧
    (Discv5.ShellSockaddr.X86_64.outputRegion (childEntry s)).Valid ∧
    (∀ a, (Discv5.ShellSockaddr.X86_64.returnSlot (childEntry s)).Contains a → (frame s.regs.rsp).Contains a) ∧
    (∀ a, (Discv5.ShellSockaddr.X86_64.outputRegion (childEntry s)).Contains a → (frame s.regs.rsp).Contains a) ∧
    (Discv5.ShellSockaddr.X86_64.returnSlot (childEntry s)).Disjoint
      (Discv5.ShellSockaddr.X86_64.outputRegion (childEntry s)) := by
  have room := e.stackRoom
  have max := s.regs.rsp.isLt
  have stackNat : (s.regs.rsp - 192#64).toNat = s.regs.rsp.toNat - 192 :=
    BitVec.toNat_sub_of_le room
  have addrNat : (s.regs.rsp - 184#64).toNat = s.regs.rsp.toNat - 184 :=
    BitVec.toNat_sub_of_le (by change 184 ≤ s.regs.rsp.toNat; omega)
  change (s.regs.rsp - 192#64).toNat + 8 ≤ 2^64 ∧ (s.regs.rsp - 184#64).toNat + 32 ≤ 2^64 ∧
    (∀ a : Val, (s.regs.rsp - 192#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 192#64).toNat + 8 →
      (s.regs.rsp - 192#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 192#64).toNat + 192) ∧
    (∀ a : Val, (s.regs.rsp - 184#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 184#64).toNat + 32 →
      (s.regs.rsp - 192#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 192#64).toNat + 192) ∧
    (∀ a : Val, (s.regs.rsp - 192#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 192#64).toNat + 8 →
      ¬ ((s.regs.rsp - 184#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 184#64).toNat + 32))
  rw [stackNat, addrNat]
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  all_goals intro a bounds; omega

theorem child_formation {g : Grants} {table socket endpoint payload s}
    (e : Entry g table socket (.send endpoint payload) s) :
    Discv5.ShellSockaddr.X86_64.Encoded (childEntry s) endpoint := by
  obtain ⟨valid, leased⟩ := child_input_extent e
  have stable := child_frame e
  have actionMemory (i : Nat) (within : i < 32) :
      (childEntry s).mem.read (s.regs.rsi + 16#64 + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.rsi + 16#64 + BitVec.ofNat 64 i) :=
    stable _ (reads_outside e _ (.inr (.inr (leased _ (Discv5.Bucket.X86_64.offset_in valid within)))))
  have endpointTagEq :
      Discv5.ShellSockaddr.X86_64.tag (childEntry s) =
        s.mem.readSize .q (s.regs.rsi + 16#64 + 8#64) := by
    change (childEntry s).mem.readSize .q (s.regs.rsi + 16#64 + 8#64) = _
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro i hi
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 (8+i) = 8#64 + BitVec.ofNat 64 i from BitVec.ofNat_add ..]
    exact actionMemory _ (by omega)
  have endpointPort :
      (childEntry s).mem.readSize .q (s.regs.rsi + 16#64) =
        s.mem.readSize .q (s.regs.rsi + 16#64) := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro i hi
    exact actionMemory _ (by omega)
  have encoded := e.actionEncoding.2.1
  cases endpoint with
  | ipv4 address port =>
    obtain ⟨udp, family, value, bytes, unused⟩ := encoded
    refine ⟨udp, endpointTagEq.trans family, endpointPort.trans value, ?_, ?_⟩
    · intro i
      exact (actionMemory _ (by have := i.isLt; omega)).trans (bytes i)
    · intro i hi
      exact (actionMemory _ (by omega)).trans (unused i hi)
  | ipv6 address port =>
    obtain ⟨udp, family, value, bytes⟩ := encoded
    refine ⟨udp, endpointTagEq.trans family, endpointPort.trans value, ?_⟩
    intro i
    exact (actionMemory _ (by have := i.isLt; omega)).trans (bytes i)

theorem sockaddr_checks {g : Grants} {table socket endpoint payload s}
    (e : Entry g table socket (.send endpoint payload) s) :
    Discv5.ShellSockaddr.X86_64.Entry .linux g (childEntry s) := by
  obtain ⟨returnValid, outValid, retIn, outIn, retApart⟩ := child_stack_extents e
  obtain ⟨inValid, inputIn⟩ := child_input_extent e
  have childLoaded : Discv5.ShellSockaddr.X86_64.ImageLoaded .linux (childEntry s).rip (childEntry s).mem := by
    unfold Discv5.ShellSockaddr.X86_64.ImageLoaded Discv5.ShellSockaddr.X86_64.memoryImage
    apply List.ext_getElem
    · simp
    · intro i fit _
      have inside : i < Discv5.ShellSockaddr.X86_64.Profile.linuxImage.length := by simpa using fit
      simp only [List.getElem_map, List.getElem_range]
      have byteLoc : (childText s.rip).Contains (childBase s.rip + BitVec.ofNat 64 i) :=
        Discv5.ENREndpoint.X86_64.region_offset _ e.childCodeValid i inside
      rw [child_site, frame_code e (child_frame e) _ (.inr byteLoc), e.childLoaded i inside]
      rw [getElem!_pos Discv5.ShellSockaddr.X86_64.Profile.linuxImage i inside]
      rfl
  have room := e.stackRoom
  have aligned := e.stackAligned
  have stackNat : (childEntry s).regs.rsp.toNat = s.regs.rsp.toNat - 192 :=
    BitVec.toNat_sub_of_le room
  have returnInside := site_inside e ⟨20, by decide⟩
  have typed := child_formation e
  refine ⟨childLoaded, e.live, e.childCodeValid, inValid, outValid, returnValid, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, retApart, ?_, ?_, ?_, ?_⟩
  · rw [stackNat]
    omega
  · have h := stack_span e (n := 192) (off := 8) (i := 0) (by decide) (by decide)
    exact (e.readGrant _ (.inl (by simpa only [BitVec.add_zero, child_stack] using h))).2
  · intro a linked
    exact e.codeGrant _ (.inr linked)
  · rintro a (input | ret)
    · exact e.readGrant _ (.inr (.inr (.inr (inputIn _ input))))
    · exact e.readGrant _ (.inl (retIn _ ret))
  · intro a inOut
    exact e.writeGrant _ (.inl (outIn _ inOut))
  · intro a linked inOut
    exact (e.codeApart _ (by simp)).2 _ linked (outIn _ inOut)
  · intro a input inOut
    exact (e.readsApart _ (by simp)).1 _ (inputIn _ input) (outIn _ inOut)
  · rw [child_continuation]
    intro h
    have lower := e.codeRoom
    change 784 ≤ s.rip.toNat at lower
    have bound := e.codeValid
    change s.rip.toNat + linuxImage.length ≤ 2^64 at bound
    have start : (childBase s.rip).toNat = s.rip.toNat - 784 := BitVec.toNat_sub_of_le lower
    have ret : (s.rip + 81#64).toNat = s.rip.toNat + 81 := by
      rw [BitVec.toNat_add]
      change (s.rip.toNat + 81) % 2^64 = s.rip.toNat + 81
      change s.rip.toNat + 160 ≤ 2^64 at bound
      exact Nat.mod_eq_of_lt (by omega)
    change (childBase s.rip).toNat ≤ (s.rip + 81#64).toNat ∧
      (s.rip + 81#64).toNat < (childBase s.rip).toNat + 135 at h
    rw [start, ret] at h
    omega
  · rw [child_continuation]
    exact (e.codeGrant _ (.inl returnInside)).2
  · rw [child_continuation]
    exact (e.codeGrant _ (.inl returnInside)).1
  · cases endpoint
    · exact .inl typed.2.1
    · exact .inr typed.2.1

theorem checked_child {g : Grants} {table socket endpoint payload s}
    (e : Entry g table socket (.send endpoint payload) s) :
    ∃ t trace,
      Discv5.ShellSockaddr.X86_64.Completed .linux (childBase s.rip) (s.rip + 81) (childEntry s) trace t ∧
      trace.length ≤ 26 ∧
      Discv5.ShellSockaddr.X86_64.Result .linux (childEntry s) t endpoint ∧
      Discv5.ShellSockaddr.X86_64.Preserved (childEntry s) t ∧
      (∀ event ∈ trace, Discv5.ShellSockaddr.X86_64.EventGranted .linux g (childEntry s) event) ∧
      Discv5.ShellSockaddr.X86_64.Frame (childEntry s) t.mem := by
  have checked := X86_64.Linux.discv5_shell_sockaddr.equal
  have entry := sockaddr_checks e
  obtain ⟨t, trace, complete, cost, unique⟩ := checked.termination g (childEntry s) entry
  have result := checked.reference g (childEntry s) t trace endpoint entry (child_formation e) complete
  have abi := checked.abi g (childEntry s) t trace entry complete
  have safety := checked.memorySafety g (childEntry s) t trace entry complete
  rw [child_continuation] at complete
  exact ⟨t, trace, complete, cost, result, abi, safety⟩

end Discv5.ShellSend.X86_64.Linux
