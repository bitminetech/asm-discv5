import Proofs.Discv5ShellReceiveX86_64WindowsReturn

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spillRegister spill_one_less spills push_effect writeN_outside offset_in
  read_write_word read_word_unchanged call_effect)

set_option maxRecDepth 4096

def afterPush (s : Cpu) (n : Nat) : Cpu :=
  { s with
    regs := {s.regs with rsp := spillAddress s n}
    mem := spills s n
    rip := s.rip + BitVec.ofNat 64 offsets[n]! }

theorem push_frame {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (n : Nat) (fit : n ≤ 6) :
    Frame owner (afterPush owner n) := by
  intro a outside
  change (spills owner n).read a = owner.mem.read a
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega)]
    intro j hj equal
    exact outside (stack owner) (by simp [ownerWrites]) (equal ▸ spill_in_stack entry (by omega) (by omega) hj)

private def pushInstruction (n : Nat) : Instr :=
  ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩

def pushTrace (s : Cpu) : Nat → List Trace
  | 0 => []
  | n + 1 => pushTrace s n ++ [.nativeInstruction (observe (afterPush s n) (pushInstruction n))]

private theorem push_decode (n : Fin 6) :
    let slot : Fin chunks.length := ⟨n.val, by change n.val < 82; have := n.isLt; omega⟩
    decode (Site.wrapper slot).encoding = some (pushInstruction n.val) ∧
      offsets[n.val]! + (pushInstruction n.val).len = offsets[n.val+1]! := by
  intro slot
  have choices : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 ∨ n.val = 5 := by
    have := n.isLt
    omega
  obtain ⟨n, fit⟩ := n
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem push_loan {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (n : Nat) (fit : n < 6) :
    AccessLoan g owner (afterPush owner n) (pushInstruction n) := by
  have span (i : Nat) (byte : i < 8) :
      (stack owner).Contains ((afterPush owner n).regs.rsp - 8#64 + BitVec.ofNat 64 i) := by
    change (stack owner).Contains (spillAddress owner n - 8#64 + BitVec.ofNat 64 i)
    rw [spill_one_less]
    exact spill_in_stack entry (by omega) (by omega) byte
  constructor
  · intro p size seen
    contradiction
  · intro p size seen
    change some ((afterPush owner n).regs.rsp - 8#64, 8) = some (p, size) at seen
    rw [Option.some.injEq, Prod.mk.injEq] at seen
    obtain ⟨rfl, rfl⟩ := seen
    exact ⟨fun i byte => ⟨stack owner, by simp [ownerWrites], span i byte⟩,
      fun i byte => entry.writes _ (by simp [ownerWrites]) _ (span i byte)⟩

theorem pushes {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (n : Nat) (fit : n ≤ 6) :
    Replay g api owner socket owner none (pushTrace owner n) [] (afterPush owner n) none := by
  induction n with
  | zero =>
    have same : afterPush owner 0 = owner := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {owner with regs := owner.regs, rip := owner.rip + 0#64} = owner
      rw [BitVec.add_zero]
    rw [same]
    exact .done _ _
  | succ n ih =>
    let slot : Fin chunks.length := ⟨n, by change n < 82; omega⟩
    have shape := push_decode ⟨n, by omega⟩
    change decode (Site.wrapper slot).encoding = some (pushInstruction n) ∧
      offsets[n]! + (pushInstruction n).len = offsets[n+1]! at shape
    have live : (afterPush owner n).ms = none := entry.running
    have source : (afterPush owner n).regs.get (spillRegister n) = owner.regs.get (spillRegister n) := by
      have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have next : step (pushInstruction n) (afterPush owner n) = afterPush owner (n+1) := by
      rw [pushInstruction, push_effect _ _ _ live, source]
      have pc : (afterPush owner n).rip + BitVec.ofNat 64 (pushInstruction n).len =
          (afterPush owner (n+1)).rip := by
        change owner.rip + BitVec.ofNat 64 offsets[n]! + BitVec.ofNat 64 (pushInstruction n).len =
          owner.rip + BitVec.ofNat 64 offsets[n+1]!
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, shape.2]
      change { (afterPush owner n) with
        regs := { (afterPush owner n).regs with rsp := spillAddress owner n - 8#64 },
        mem := (spills owner n).writeSize .q (spillAddress owner n - 8#64) (owner.regs.get (spillRegister n)),
        rip := (afterPush owner n).rip + BitVec.ofNat 64 (pushInstruction n).len } = _
      rw [pc, spill_one_less]
      rfl
    have linked : (⟨owner.rip, body.length⟩ : Region) ∈ linkedCode owner := by simp [linkedCode, codeRegions]
    have loaded := stable_loaded entry (push_frame entry n (by omega)) linked entry.wrapper
    have retire := retire_wrapper (error := none) entry loaded slot live rfl shape.1
      (push_loan entry n (by omega))
    rw [next] at retire
    exact (ih (by omega)).append retire

private theorem spill_nat {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) {n : Nat} (bound : n ≤ 6) :
    (spillAddress owner n).toNat = owner.regs.rsp.toNat - 8 * n := by
  have room := entry.stackRoom
  have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have le : (BitVec.ofNat 64 (8 * n)).toNat ≤ owner.regs.rsp.toNat := by
    rw [v]
    omega
  rw [spillAddress, BitVec.toNat_sub_of_le le, v]

private theorem spills_separate {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner)
    {i k j q : Nat} (ip : 0 < i) (kp : 0 < k) (ib : i ≤ 6) (kb : k ≤ 6)
    (distinct : i ≠ k) (jb : j < 8) (qb : q < 8) :
    spillAddress owner i + BitVec.ofNat 64 j ≠ spillAddress owner k + BitVec.ofNat 64 q := by
  intro same
  have h := congrArg BitVec.toNat same
  have limit := owner.regs.rsp.isLt
  have room := entry.stackRoom
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    spill_nat entry ib, spill_nat entry kb,
    Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (show q < 2^64 by omega),
    Nat.mod_eq_of_lt (show owner.regs.rsp.toNat - 8 * i + j < 2^64 by omega),
    Nat.mod_eq_of_lt (show owner.regs.rsp.toNat - 8 * k + q < 2^64 by omega)] at h
  omega

private theorem spills_saved {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (n : Nat) (fit : n ≤ 6)
    {k : Nat} (saved : k < n) :
    (spills owner n).readSize .q (spillAddress owner (k + 1)) = owner.regs.get (spillRegister k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases last : k = n
    · subst k
      exact read_write_word _ _ _
    · have unchanged :
          ((spills owner n).writeSize .q (spillAddress owner (n + 1))
            (owner.regs.get (spillRegister n))).readSize .q (spillAddress owner (k + 1)) =
            (spills owner n).readSize .q (spillAddress owner (k + 1)) := by
        apply read_word_unchanged
        intro i hi
        exact writeN_outside _ _ _ _ _ (fun j hj =>
          spills_separate entry (by omega) (by omega) (by omega) (by omega) (by omega) hi hj)
      rw [unchanged]
      exact ih (by omega) (by omega)

theorem saved_registers {g api table socket deadline owner} (entry : Entry g api table socket deadline owner) :
    SavedRegisters owner (afterPush owner 6) := fun k fit => spills_saved entry 6 (by decide) fit

def prepareInstructions : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 200), 7⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩]

def preparedState (owner : Cpu) : Nat → Cpu
  | 0 => afterPush owner 6
  | n + 1 => step prepareInstructions[n]! (preparedState owner n)

def preparedOffsets : List Nat := [10, 17, 20, 23, 26]

def preparedTrace (owner : Cpu) : Nat → List Trace
  | 0 => pushTrace owner 6
  | n + 1 => preparedTrace owner n ++
    [.nativeInstruction (observe (preparedState owner n) prepareInstructions[n]!)]

private theorem prepare_layout (owner : Cpu) (live : owner.ms = none)
    (n : Nat) (fit : n ≤ 4) :
    let s := preparedState owner n
    s.ms = none ∧ s.rip = owner.rip + BitVec.ofNat 64 preparedOffsets[n]! ∧
      s.mem = spills owner 6 ∧
      s.regs = {owner.regs with
        rsp := if n = 0 then spillAddress owner 6 else localBase owner
        rbx := if 2 ≤ n then owner.regs.rdi else owner.regs.rbx
        rbp := if 3 ≤ n then owner.regs.rsi else owner.regs.rbp
        r12 := if 4 ≤ n then owner.regs.rdx else owner.regs.r12} := by
  have each : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  have full (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  have prologueOffset : offsets[6]! = 10 := rfl
  rcases each with rfl | rfl | rfl | rfl | rfl <;>
    simp [preparedState, prepareInstructions, preparedOffsets, afterPush, spillAddress, localBase,
      step, Cpu.stopped, live, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand,
      Cpu.writeOperand, wellFormed2, Operand.isMem, Regs.get, Regs.set, Value.writeView, Value.trunc,
      Flags.subResult, Size.mask, full, BitVec.add_assoc, BitVec.sub_sub, prologueOffset]

theorem prepared_direction (owner : Cpu) (live : owner.ms = none) :
    (preparedState owner 4).flags.df = owner.flags.df := by
  simp [preparedState, prepareInstructions, afterPush, step, Cpu.stopped, live, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, wellFormed2,
    Operand.isMem, Regs.get, Regs.set, Flags.sub, Flags.fromResult]

theorem prepare_replay {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (n : Nat) (fit : n ≤ 4) :
    Replay g api owner socket owner none (preparedTrace owner n) [] (preparedState owner n) none := by
  induction n with
  | zero => exact pushes entry 6 (by decide)
  | succ n ih =>
    let slot : Fin chunks.length := ⟨6+n, by change 6+n < 82; omega⟩
    obtain ⟨live, pc, mem, _⟩ := prepare_layout owner entry.running n (by omega)
    have decodeAt : decode (Site.wrapper slot).encoding = some prepareInstructions[n]! ∧
        owner.rip + BitVec.ofNat 64 preparedOffsets[n]! = (Site.wrapper slot).pc owner.rip ∧
        AccessLoan g owner (preparedState owner n) prepareInstructions[n]! := by
      have each : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases each with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, by
        constructor <;> intro p size seen <;> contradiction⟩
    have frame : Frame owner (preparedState owner n) := by
      intro a outside
      rw [mem]
      exact push_frame entry 6 (by decide) a outside
    have linked : (⟨owner.rip, body.length⟩ : Region) ∈ linkedCode owner := by simp [linkedCode, codeRegions]
    have loaded := stable_loaded entry frame linked entry.wrapper
    exact (ih (by omega)).append (retire_wrapper entry loaded slot live (pc.trans decodeAt.2.1)
      decodeAt.1 decodeAt.2.2)

theorem reaches_first_clock_call {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) :
    let s := preparedState owner 4
    Replay g api owner socket owner none (preparedTrace owner 4) [] s none ∧
      s.ms = none ∧ s.rip = owner.rip + 26 ∧ s.regs.rsp = localBase owner ∧
      s.regs.rbx = owner.regs.rdi ∧ s.regs.rbp = owner.regs.rsi ∧ s.regs.r12 = owner.regs.rdx ∧
      Frame owner s ∧ SavedRegisters owner s := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  obtain ⟨live, pc, mem, regs⟩ := prepare_layout owner entry.running 4 (by decide)
  refine ⟨prepare_replay entry 4 (by decide), live, pc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs]; rfl
  · rw [regs]; rfl
  · rw [regs]; rfl
  · rw [regs]; rfl
  · intro a outside
    rw [mem]
    exact push_frame entry 6 (by decide) a outside
  · intro k fit
    rw [mem]
    exact saved_registers entry k fit

def firstClockCall : Instr := ⟨.call (.rel (-863)), 5⟩

def enterCallState (s : Cpu) (dest link : Val) : Cpu := (s.push .q link).setRip dest

def enterClockState (owner s : Cpu) (link : Val) : Cpu :=
  enterCallState s (clockPC owner.rip) link

def firstClockState (owner s : Cpu) : Cpu := enterClockState owner s (owner.rip + 0x1f)

theorem stack_offset {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) {off : Nat} (fits : off < 304) :
    (stack owner).Contains ((stack owner).base + BitVec.ofNat 64 off) :=
  offset_in (entry.regionsValid _ (by simp [ownerWrites])) fits

theorem clock_return_word_in_stack {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) {j : Nat} (fits : j < 8) :
    (stack owner).Contains (localBase owner - 8#64 + BitVec.ofNat 64 j) := by
  have base : localBase owner - 8#64 = (stack owner).base + 48#64 := by
    change owner.regs.rsp - 248#64 - 8#64 = owner.regs.rsp - 304#64 + 48#64
    rw [BitVec.sub_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [base, BitVec.add_assoc, show 48#64 = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]
  exact stack_offset entry (by omega)

theorem relative_call_replay {g api table socket deadline owner s} {pending : Option UInt32}
    (entry : Entry g api table socket deadline owner) (frame : Frame owner s)
    (live : s.ms = none) (rsp : s.regs.rsp = localBase owner)
    (slot : Fin chunks.length) (pc : s.rip = (Site.wrapper slot).pc owner.rip)
    (dest displacement link : Val) (canonicalDest : canonical dest = true) (decoded : decode (Site.wrapper slot).encoding = some ⟨.call (.rel displacement), 5⟩)
    (target : s.rip + 5#64 + displacement = dest)
    (ret : s.rip + 5#64 = link) :
    let child := enterCallState s dest link
    Replay g api owner socket s pending [.nativeInstruction (observe s ⟨.call (.rel displacement), 5⟩)] []
      child pending ∧ child.ms = none ∧ child.rip = dest ∧
      child.regs.rsp = localBase owner - 8#64 ∧ resume child = link ∧ Frame owner child ∧
      ∀ a, ¬(⟨localBase owner - 8#64, 8⟩ : Region).Contains a → child.mem.read a = s.mem.read a := by
  have executed : step ⟨.call (.rel displacement), 5⟩ s = enterCallState s dest link := by
    rw [call_effect _ _ live (target ▸ canonicalDest), target, ret]
    rfl
  have region : (⟨owner.rip, body.length⟩ : Region) ∈ linkedCode owner := by simp [linkedCode, codeRegions]
  have loaded := stable_loaded entry frame region entry.wrapper
  have granted : AccessLoan g owner s ⟨.call (.rel displacement), 5⟩ := by
    constructor
    · intro p n seen
      contradiction
    · intro p n seen
      change some (s.regs.rsp - 8#64, 8) = some (p, n) at seen
      rw [Option.some.injEq, Prod.mk.injEq] at seen
      obtain ⟨rfl, rfl⟩ := seen
      rw [rsp]
      exact ⟨fun j fits => ⟨stack owner, by simp [ownerWrites], clock_return_word_in_stack entry fits⟩,
        fun j fits => entry.writes _ (by simp [ownerWrites]) _ (clock_return_word_in_stack entry fits)⟩
  have replay := retire_wrapper (error := pending) entry loaded slot live pc decoded granted
  rw [executed] at replay
  refine ⟨replay, live, rfl, ?_, ?_, ?_, ?_⟩
  · change s.regs.rsp - 8#64 = _
    rw [rsp]
  · exact read_write_word _ _ _
  · intro a outside
    change (s.mem.writeN (s.regs.rsp - 8#64) link 8).read a = owner.mem.read a
    rw [writeN_outside, frame a outside]
    intro j fits same
    rw [rsp] at same
    exact outside _ (by simp [ownerWrites]) (same ▸ clock_return_word_in_stack entry fits)

  · intro a outside
    change (s.mem.writeN (s.regs.rsp - 8#64) link 8).read a = s.mem.read a
    apply writeN_outside
    intro j fits same
    apply outside
    rw [rsp] at same
    rw [same]
    have regValid : (⟨localBase owner - 8#64, 8⟩ : Region).Valid := by
      change (localBase owner - 8#64).toNat + 8 ≤ 2^64
      have room := entry.stackRoom
      have size := owner.regs.rsp.isLt
      rw [localBase, BitVec.sub_sub]
      change (owner.regs.rsp - 256#64).toNat + 8 ≤ 2^64
      rw [BitVec.toNat_sub_of_le (by change 256 ≤ owner.regs.rsp.toNat; omega)]
      change owner.regs.rsp.toNat - 256 + 8 ≤ 2^64
      omega
    exact offset_in regValid fits

theorem clock_call_replay {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (frame : Frame owner s)
    (live : s.ms = none) (rsp : s.regs.rsp = localBase owner)
    (slot : Fin chunks.length) (pc : s.rip = (Site.wrapper slot).pc owner.rip)
    (displacement link : Val) (decoded : decode (Site.wrapper slot).encoding = some ⟨.call (.rel displacement), 5⟩)
    (target : s.rip + 5#64 + displacement = clockPC owner.rip)
    (ret : s.rip + 5#64 = link) :
    let child := enterClockState owner s link
    Replay g api owner socket s none [.nativeInstruction (observe s ⟨.call (.rel displacement), 5⟩)] []
      child none ∧ child.ms = none ∧ child.rip = clockPC owner.rip ∧
      child.regs.rsp = localBase owner - 8#64 ∧ resume child = link ∧ Frame owner child ∧
      ∀ a, ¬(⟨localBase owner - 8#64, 8⟩ : Region).Contains a → child.mem.read a = s.mem.read a := by
  let clockRegion := Discv5.ShellNow.X86_64.Windows.text (clockPC owner.rip)
  have clockLinked : clockRegion ∈ linkedCode owner := by simp [clockRegion, linkedCode]
  have valid := entry.regionsValid clockRegion (by simp [clockLinked])
  have clockInside : clockRegion.Contains (clockPC owner.rip) := by
    have start := offset_in valid (i := 0) (by
      change 0 < Discv5.ShellNow.X86_64.Windows.image.length
      decide)
    change clockRegion.Contains (clockPC owner.rip + 0#64) at start
    simpa only [BitVec.add_zero] using start
  exact relative_call_replay entry frame live rsp slot pc (clockPC owner.rip) displacement link
    (entry.execute clockRegion clockLinked _ clockInside).2 decoded target ret

theorem first_clock_call_replay {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (frame : Frame owner s)
    (live : s.ms = none) (pc : s.rip = owner.rip + 26) (rsp : s.regs.rsp = localBase owner) :
    Replay g api owner socket s none [.nativeInstruction (observe s firstClockCall)] []
      (firstClockState owner s) none ∧
    (firstClockState owner s).ms = none ∧
    (firstClockState owner s).rip = clockPC owner.rip ∧
    (firstClockState owner s).regs.rsp = localBase owner - 8#64 ∧
    resume (firstClockState owner s) = owner.rip + 0x1f ∧ Frame owner (firstClockState owner s) ∧
    ∀ a, ¬(⟨localBase owner - 8#64, 8⟩ : Region).Contains a →
      (firstClockState owner s).mem.read a = s.mem.read a := by
  have target : s.rip + 5#64 + (-863#64) = clockPC owner.rip := by
    rw [pc]
    simp only [BitVec.add_assoc, clockPC, BitVec.sub_eq_add_neg]
    rfl
  have link : s.rip + 5#64 = owner.rip + 0x1f := by rw [pc, BitVec.add_assoc]; rfl
  exact clock_call_replay entry frame live rsp
    ⟨10, by decide⟩ pc (-863#64) (owner.rip + 0x1f) (by decide +kernel) target link

end Discv5.ShellReceive.X86_64.Windows
