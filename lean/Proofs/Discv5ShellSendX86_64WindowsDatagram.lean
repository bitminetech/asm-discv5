import Proofs.Discv5ShellSendX86_64WindowsChildCall

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.ShellSend.X86_64.Linux (readBytes actionRegion)
open Discv5.Bucket.X86_64 (spillAddress)
open Discv5.ShellSockaddr (UDPEndpoint Layout sockaddr)
open Discv5.ShellSockaddr.X86_64 (shift_span)

set_option maxRecDepth 4000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem stack_byte_nat {s : Cpu} (room : 240 ≤ s.regs.rsp.toNat)
    {n i : Nat} (space : n ≤ 240) (fits : i < n) :
    (s.regs.rsp - BitVec.ofNat 64 n + BitVec.ofNat 64 i).toNat = s.regs.rsp.toNat - n + i := by
  have max := s.regs.rsp.isLt
  have off : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have byte : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have enough : BitVec.ofNat 64 n ≤ s.regs.rsp := by
    change (BitVec.ofNat 64 n).toNat ≤ s.regs.rsp.toNat
    omega
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le enough, off, byte, Nat.mod_eq_of_lt (by omega)]

theorem slots_separate {s : Cpu} (room : 240 ≤ s.regs.rsp.toNat)
    {x y i j : Nat} (xp : 0 < x) (yp : 0 < y) (xb : x ≤ 30) (yb : y ≤ 30)
    (distinct : x ≠ y) (first : i < 8) (second : j < 8) :
    spillAddress s x + BitVec.ofNat 64 i ≠ spillAddress s y + BitVec.ofNat 64 j := by
  intro h
  have eq := congrArg BitVec.toNat h
  change (s.regs.rsp - BitVec.ofNat 64 (8*x) + BitVec.ofNat 64 i).toNat =
    (s.regs.rsp - BitVec.ofNat 64 (8*y) + BitVec.ofNat 64 j).toNat at eq
  rw [stack_byte_nat room (by omega) (by omega), stack_byte_nat room (by omega) (by omega)] at eq
  omega

theorem destination_address (s : Cpu) : sockaddrAddress s = s.regs.rsp - 184 := by
  unfold sockaddrAddress localSP
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

structure Prepared (api : APIs) (s v : Cpu) : Prop where
  live : v.ms = none
  frame : Frame api s v
  stack : v.regs.rsp = localSP s
  context : v.regs.rbx = s.regs.rdi
  action : v.regs.rbp = s.regs.rsi
  event : v.regs.r12 = s.regs.rdx

def datagramLayout (socket : Socket) (endpoint : UDPEndpoint) : Layout :=
  sockaddr .windows socket.family endpoint

theorem child_outcome {api g table socket endpoint payload s}
    (entry : ScopedEntry api g table socket (.send endpoint payload) s) :
    ∃ (t : Cpu) (trace : List Access),
      Edge api g table socket s.rip (continuation s) .idle (childEntry s)
        (trace.map Observation.child) [] .idle t ∧
      trace.length ≤ 26 ∧ Prepared api s t ∧ t.rip = s.rip + 83 ∧
      t.regs.rax = BitVec.ofNat 64 (datagramLayout socket endpoint).length ∧
      (∀ i < 32, t.mem.read (sockaddrAddress s + BitVec.ofNat 64 i) =
        ((datagramLayout socket endpoint).byte i).toBitVec) ∧
      Linux.Saved s t ∧ Linux.encodeEvent s t {} ∧
      trace = Discv5.ShellSockaddr.X86_64.nativeTrace .windows (childEntry s) := by
  obtain ⟨t, trace, edge, cost, typed, abi, _, framed, changedOnlySockaddr, observed⟩ :=
    checked_child entry (child_frame entry) rfl entry.live rfl rfl rfl
      (child_continuation s) (child_formation entry)
  have returnPC : t.rip = s.rip + 83 := abi.2.1.trans (child_continuation s)
  have stack : t.regs.rsp = localSP s := by
    rw [abi.2.2.1, child_stack, localSP, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have layoutPair : t.regs.rax = BitVec.ofNat 64 (datagramLayout socket endpoint).length ∧
      (∀ i < 32, t.mem.read (sockaddrAddress s + BitVec.ofNat 64 i) =
        ((datagramLayout socket endpoint).byte i).toBitVec) := by
    have familyValue : (childEntry s).regs.rsi = socket.family.toBitVec :=
      child_family.trans entry.socketEncoded.2
    unfold Discv5.ShellSockaddr.X86_64.Result at typed
    simpa [datagramLayout, Discv5.ShellSockaddr.X86_64.family, Discv5.ShellSockaddr.X86_64.output,
      Discv5.ShellSockaddr.X86_64.profileABI, familyValue, child_pointer] using typed
  refine ⟨t, trace, edge, cost, ⟨abi.1, framed, stack, ?_, ?_, ?_⟩, returnPC,
    layoutPair.1, layoutPair.2, ?_, ?_, observed⟩
  · exact abi.2.2.2 .rbx (by simp)
  · exact abi.2.2.2 .rbp (by simp)
  · exact abi.2.2.2 .r12 (by simp)
  · intro i used
    calc
      _ = (childEntry s).mem.readSize .q (Discv5.Bucket.X86_64.spillAddress s (i+1)) := by
        apply Discv5.Bucket.X86_64.read_word_unchanged
        intro j hj
        apply changedOnlySockaddr
        intro inside
        change (sockaddrAddress s).toNat ≤
            (Discv5.Bucket.X86_64.spillAddress s (i+1) + BitVec.ofNat 64 j).toNat ∧
          (Discv5.Bucket.X86_64.spillAddress s (i+1) + BitVec.ofNat 64 j).toNat <
            (sockaddrAddress s).toNat + 32 at inside
        rw [destination_address] at inside
        have room := entry.stackRoom
        rw [BitVec.toNat_sub_of_le (by change 184 ≤ s.regs.rsp.toNat; omega)] at inside
        unfold Discv5.Bucket.X86_64.spillAddress at inside
        rw [stack_byte_nat room (by omega) (by omega)] at inside
        rw [show (184 : Val).toNat = 184 from rfl] at inside
        omega
      _ = (afterEvent s 3).mem.readSize .q (Discv5.Bucket.X86_64.spillAddress s (i+1)) := by
        apply Discv5.Bucket.X86_64.read_word_unchanged
        intro j hj
        apply Discv5.Bucket.X86_64.writeN_outside
        intro q hq same
        exact slots_separate entry.stackRoom (x := i+1) (y := 30)
          (by omega) (by decide) (by omega) (by decide) (by omega) hj hq same
      _ = _ := initialized_saved entry 3 (by decide) i used
  · have eventValid := entry.dataValid (Linux.eventRegion s) (by simp [writableRegions])
    obtain ⟨_, _, _, outputIn, _⟩ := child_stack_geometry entry (u := childEntry s) rfl rfl
    have same (off : Nat) (fit : off + 8 ≤ 24) :
        t.mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 off) =
          (Linux.startingBranch s).mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 off) := by
      apply Discv5.Bucket.X86_64.read_word_unchanged
      intro i hi
      have event : (Linux.eventRegion s).Contains (s.regs.rdx + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
        shift_span eventValid fit i hi
      have notStack : ¬(frame s.regs.rsp).Contains (s.regs.rdx + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
        fun stack => stack_separate_event entry _ stack event
      rw [changedOnlySockaddr _ (fun inside => notStack (outputIn _ inside))]
      apply Discv5.Bucket.X86_64.writeN_outside
      intro j hj equal
      apply notStack
      rw [equal]
      change j < 8 at hj
      simpa only [BitVec.add_zero] using stack_span entry (n := 240) (off := 0) (i := j) (by decide) (by omega)
    have size := same 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at size
    have initialized := Linux.event_initialized s
    exact ⟨size.trans initialized.1, (same 8 (by decide)).trans initialized.2.1,
      (same 16 (by decide)).trans initialized.2.2⟩

def setFamilyError (v : Cpu) : Cpu :=
  {v with regs := {v.regs with r13 := 10047}, rip := v.rip + 6}

def testDestination (v : Cpu) : Cpu :=
  let u := setFamilyError v
  {u with
    flags := Flags.logic .q v.regs.rax (v.oracle.bits v.oracle.cursor) v.flags
    oracle := {v.oracle with cursor := v.oracle.cursor + 1}
    rip := u.rip + 3}

def routeDestination (v : Cpu) : Cpu :=
  let u := testDestination v
  u.setRip (u.rip + 2 + (if v.regs.rax = 0#64 then 47 else 0))

theorem destination_step {api g table socket action s v}
    (entry : ScopedEntry api g table socket action s) (prep : Prepared api s v)
    (pc : v.rip = s.rip + 83) :
    ∃ trace, Replay api g table socket s.rip (continuation s) .idle v trace [] .idle
      (routeDestination v) ∧ trace.length = 3 ∧ trace = routeTrace s := by
  have live1 : (setFamilyError v).ms = none := prep.live
  have live2 : (testDestination v).ms = none := prep.live
  have setErr : step ⟨.mov .d (.reg .r13) (.imm 10047), 6⟩ v = setFamilyError v := by
    rw [step_mov_reg_imm .d .r13 10047 prep.live]
    simp [setFamilyError, Regs.set, Value.writeView, Value.trunc, Size.mask]
  have test : step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (setFamilyError v) = testDestination v := by
    rw [step_test_reg_reg .q .rax .rax live1]
    simp [setFamilyError, testDestination, Cpu.getReg, Regs.get, Value.trunc_q]
  have position : (testDestination v).rip + 2#64 + 47#64 = (Site.wrapper ⟨35, by decide⟩).address s.rip := by
    simp [testDestination, setFamilyError, pc, BitVec.add_assoc]
    rfl
  have target : canonical ((testDestination v).rip + 2#64 + 47#64) = true := by
    rw [position]
    exact entry.siteCanonical (.wrapper ⟨35, by decide⟩)
  have condition : Cc.e.eval (testDestination v).flags = decide (v.regs.rax = 0#64) := by
    simp [testDestination, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, beq_iff_eq]
    by_cases h : v.regs.rax = 0#64 <;> simp [beq_iff_eq, h]
  have branch : step ⟨.jcc .e 47, 2⟩ (testDestination v) = routeDestination v := by
    rw [step_jcc .e 47 live2 (fun _ => target), condition]
    by_cases h : v.regs.rax = 0#64 <;> simp [h, routeDestination, Cpu.setRip]
  have at1 : (setFamilyError v).rip = (Site.wrapper ⟨21, by decide⟩).address s.rip := by
    simp [setFamilyError, pc, BitVec.add_assoc]
    rfl
  have at2 : (testDestination v).rip = (Site.wrapper ⟨22, by decide⟩).address s.rip := by
    simp [testDestination, setFamilyError, pc, BitVec.add_assoc]
    rfl
  have startPC : v.rip = (Site.wrapper ⟨20, by decide⟩).address s.rip := pc
  have frame1 : Frame api s (setFamilyError v) := prep.frame
  have frame2 : Frame api s (testDestination v) := prep.frame
  have a := entry.userStep prep.frame (.wrapper ⟨20, by decide⟩) startPC prep.live setErr .idle
  have b := entry.userStep frame1 (.wrapper ⟨21, by decide⟩) at1 live1 test .idle
  have d := entry.userStep frame2 (.wrapper ⟨22, by decide⟩) at2 live2 branch .idle
  refine ⟨_, .extend a (.extend b (.extend d (.empty _ _))), rfl, ?_⟩
  change [Observation.ordinary ⟨v.rip, 6, none, none⟩, Observation.ordinary ⟨(setFamilyError v).rip, 3, none, none⟩,
    Observation.ordinary ⟨(testDestination v).rip, 2, none, none⟩] = _
  rw [pc, at1, at2]
  rfl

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

end Discv5.ShellSend.X86_64.Windows
