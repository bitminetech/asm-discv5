import Proofs.Discv5ShellSendX86_64WindowsPrepare
import Proofs.Discv5ShellSendX86_64WindowsChild

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSend.X86_64.Linux
  (actionKind)

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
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
  {u with regs := {u.regs with rdx := sockaddrAddress s}, rip := s.rip + 78}

def childEntry (s : Cpu) : Cpu :=
  let u := sockaddrArgs s
  {u with
    regs := {u.regs with rsp := s.regs.rsp - 240}
    mem := u.mem.writeSize .q (s.regs.rsp - 240) (s.rip + 83)
    rip := childPC s.rip}

theorem child_stack {s : Cpu} : (childEntry s).regs.rsp = s.regs.rsp - 240 := rfl

theorem child_pointer {s : Cpu} : (childEntry s).regs.rdx = sockaddrAddress s := rfl

theorem child_input {s : Cpu} : (childEntry s).regs.rdi = s.regs.rsi + 16 := rfl

theorem child_family {s : Cpu} : (childEntry s).regs.rsi = s.mem.readSize .q (s.regs.rdi + 8) := rfl

theorem child_site {s : Cpu} : (childEntry s).rip = childPC s.rip := rfl

theorem child_continuation (s : Cpu) :
    Discv5.ShellSockaddr.X86_64.continuation (childEntry s) = s.rip + 83 := by
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem child_frame {api g table socket act s} (entry : ScopedEntry api g table socket act s) :
    Frame api s (childEntry s) := by
  have stable : Frame api s (sockaddrArgs s) := event_frame entry 3 (by decide)
  apply write_word_frame stable
  intro i fit
  have inside := stack_span entry (n := 240) (off := 0) (i := i) (by decide) (by omega)
  exact .inl (by simpa only [BitVec.add_zero] using inside)

theorem walkToChild {api g table socket endpoint payload s}
    (entry : ScopedEntry api g table socket (.send endpoint payload) s) :
    ∃ trace, Replay api g table socket s.rip (continuation s)
      .idle (startingBranch s) trace [] .idle (childEntry s) ∧ trace.length = 4 ∧ trace = childSetupTrace s := by
  have live0 : (startingBranch s).ms = none := entry.live
  have live1 : (endpointArg s).ms = none := entry.live
  have live2 : (familyArg s).ms = none := entry.live
  have live3 : (sockaddrArgs s).ms = none := entry.live
  have stable := event_frame entry 3 (by decide)
  have sendKind : actionKind s = 1#64 := entry.actionEncoded.1
  let endpointEA : Ea := {base := some .rbp, disp := 16}
  let familyEA : Ea := {base := some .rbx, disp := 8}
  have endpointExec : step ⟨.lea .q .rdi endpointEA, 4⟩ (startingBranch s) = endpointArg s := by
    rw [step_lea .q .rdi endpointEA live0 rfl]
    simp [endpointArg, startingBranch, afterKindTest, Cpu.setRip, sendKind, endpointEA, Ea.offset,
      Regs.get, Regs.set, Value.writeView, moveArgs, afterErrorDefault, afterEvent, BitVec.add_assoc]
  have familyExec : step ⟨.mov .q (.reg .rsi) (.mem familyEA), 4⟩ (endpointArg s) = familyArg s := by
    have stableWord := context_word entry (t := endpointArg s) stable 8 (by decide)
    rw [step_mov_reg_mem .q .rsi familyEA live1 rfl]
    have saved : (endpointArg s).regs.get .rbx = s.regs.rdi := rfl
    have ea : familyEA.addr (endpointArg s) ((endpointArg s).rip + 4#64) = s.regs.rdi + 8#64 := by
      simp [familyEA, Ea.addr, Ea.offset, saved]
    rw [ea, stableWord, Value.writeView_q]
    simp [familyArg, endpointArg, Regs.set, BitVec.add_assoc]
  let localEA : Ea := {base := some .rsp, disp := 48}
  have sockaddrExec : step ⟨.lea .q .rdx localEA, 5⟩ (familyArg s) = sockaddrArgs s := by
    rw [step_lea .q .rdx localEA live2 rfl]
    simp [sockaddrArgs, familyArg, endpointArg, startingBranch, afterKindTest, afterEvent, allocate,
      moveArgs, afterErrorDefault, Cpu.setRip, Regs.set, Regs.get, Cpu.getReg, Value.writeView,
      localEA, Ea.offset, sockaddrAddress, Value.trunc_q, BitVec.add_assoc]
  have childIn : childCode s.rip ∈ textRegions s.rip := by simp [textRegions]
  have inside : (childCode s.rip).Contains (childPC s.rip + 0#64) :=
    Discv5.ENREndpoint.X86_64.region_offset _ (entry.textValid _ childIn) 0 (by change 0 < Discv5.ShellSockaddr.X86_64.Profile.windowsImage.length; decide)
  have target : canonical (childPC s.rip) = true :=
    (entry.codeGrant _ childIn _ (by simpa only [BitVec.add_zero] using inside)).2
  have callExec : step ⟨.call (.rel (-0x3f3)), 5⟩ (sockaddrArgs s) = childEntry s := by
    rw [child_call_step s.rip _ live3 rfl target]
    have stack : (sockaddrArgs s).regs.rsp - 8#64 = s.regs.rsp - 240#64 := by
      change s.regs.rsp - 232#64 - 8#64 = s.regs.rsp - 240#64
      rw [BitVec.sub_sub]
      rfl
    simp [childEntry, Cpu.push, Cpu.setRip, Cpu.writeMem, Cpu.setReg, Regs.set, stack, Regs.get]
  have startPC : (startingBranch s).rip = (Site.wrapper ⟨16, by decide⟩).address s.rip := by
    simp [startingBranch, Cpu.setRip, sendKind]
    rfl
  have stable0 : Frame api s (startingBranch s) := stable
  have stable1 : Frame api s (endpointArg s) := stable
  have stable2 : Frame api s (familyArg s) := stable
  have stable3 : Frame api s (sockaddrArgs s) := stable
  have a := entry.userStep stable0 (.wrapper ⟨16, by decide⟩) startPC live0 endpointExec .idle
  have b := entry.userStep stable1 (.wrapper ⟨17, by decide⟩) rfl live1 familyExec .idle
  have c := entry.userStep stable2 (.wrapper ⟨18, by decide⟩) rfl live2 sockaddrExec .idle
  have d := entry.userStep stable3 (.wrapper ⟨19, by decide⟩) rfl live3 callExec .idle
  refine ⟨_, .extend a (.extend b (.extend c (.extend d (.empty _ _)))), rfl, ?_⟩
  have branchPC : (startingBranch s).rip = s.rip + 65 := startPC
  have sp : (sockaddrArgs s).regs.rsp - 8 = s.regs.rsp - 240 := by
    change s.regs.rsp - 232#64 - 8#64 = s.regs.rsp - 240#64
    rw [BitVec.sub_sub]
    rfl
  change [Observation.ordinary (observe (startingBranch s) (siteInstr ⟨16, by decide⟩)),
    Observation.ordinary (observe (endpointArg s) (siteInstr ⟨17, by decide⟩)),
    Observation.ordinary (observe (familyArg s) (siteInstr ⟨18, by decide⟩)),
    Observation.ordinary (observe (sockaddrArgs s) (siteInstr ⟨19, by decide⟩))] = _
  unfold childSetupTrace
  rw [show observe (startingBranch s) (siteInstr ⟨16, by decide⟩) =
    ⟨s.rip + 65, 4, none, none⟩ by rw [← branchPC]; rfl]
  have familyAddress : familyEA.addr (endpointArg s) ((endpointArg s).rip + 4#64) =
      s.regs.rdi + 8#64 := by
    simp [familyEA, Ea.addr, Ea.offset, show (endpointArg s).regs.get .rbx = s.regs.rdi from rfl]
  change [_, Observation.ordinary ⟨_, 4, some (familyEA.addr (endpointArg s)
      ((endpointArg s).rip + 4#64), 8), none⟩, _,
      Observation.ordinary ⟨_, 5, none, some ((sockaddrArgs s).regs.rsp - 8, 8)⟩] = _
  rw [sp, familyAddress]
  rfl

theorem child_formation {api} {g : Grants} {table socket endpoint payload s}
    (entry : ScopedEntry api g table socket (.send endpoint payload) s) :
    Discv5.ShellSockaddr.X86_64.Encoded (childEntry s) endpoint := by
  obtain ⟨valid, leased⟩ := child_input_geometry entry (u := childEntry s) rfl
  have stable := child_frame entry
  have actionMemory (i : Nat) (within : i < 32) :
      (childEntry s).mem.read (s.regs.rsi + 16#64 + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.rsi + 16#64 + BitVec.ofNat 64 i) :=
    stable _ (entry.stable _ (by simp [inputRegions]) _
      (leased _ (Discv5.Bucket.X86_64.offset_in valid within)))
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
  have encoded := entry.actionEncoded.2.1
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

end Discv5.ShellSend.X86_64.Windows
