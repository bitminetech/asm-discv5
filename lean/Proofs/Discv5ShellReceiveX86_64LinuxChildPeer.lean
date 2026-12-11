import Proofs.Discv5ShellReceiveX86_64LinuxPeer

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.ShellSend.X86_64.Linux (patchMemory patch_outside patch_readN patch_writeN)

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

theorem patch_endpoint_instruction (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8) (bs : List UInt8)
    (decoded : Discv5.ShellEndpoint.X86_64.decode bs = some instr) (live : s.ms = none)
    (rd : ReadOutside a (Discv5.ShellEndpoint.X86_64.observe s instr))
    (wr : WriteOutside a (Discv5.ShellEndpoint.X86_64.observe s instr)) :
    Discv5.ShellEndpoint.X86_64.observe (patch s a byte) instr = Discv5.ShellEndpoint.X86_64.observe s instr ∧
    step instr (patch s a byte) = patch (step instr s) a byte := by
  unfold Discv5.ShellEndpoint.X86_64.decode at decoded
  split at decoded <;> cases decoded
  all_goals
    refine ⟨rfl, ?_⟩
    have read (p k) (eq : (Discv5.ShellEndpoint.X86_64.observe s _).read = some (p,k)) :
        (patchMemory s.mem a byte).readN p k = s.mem.readN p k :=
      patch_readN _ _ _ _ _ (rd p k eq)
    have write (p k) (eq : (Discv5.ShellEndpoint.X86_64.observe s _).write = some (p,k)) (v : Val) :
        (patchMemory s.mem a byte).writeN p v k = patchMemory (s.mem.writeN p v k) a byte :=
      patch_writeN _ _ _ _ _ _ (wr p k eq)
    simp [Discv5.ShellEndpoint.X86_64.observe, Discv5.ShellSockaddr.X86_64.observe,
      Discv5.ShellSockaddr.X86_64.memory, Ea.addr, Ea.offset, Regs.get, Size.bytes] at read write
    simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked, Cpu.setRip, Cpu.setReg,
      Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked, Cpu.halt,
      Discv5.ShellEndpoint.X86_64.compareFamily, Discv5.ShellEndpoint.X86_64.mergePrefix,
      Discv5.ShellSockaddr.X86_64.branch, Discv5.ShellSockaddr.X86_64.memory,
      Discv5.ShellSockaddr.X86_64.zeroRax, Discv5.ShellSockaddr.X86_64.setLength, patch,
      Mem.readSize, Mem.writeSize, Size.bytes, read, write]
    <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, patch]) | rfl)
  by_cases branch : Cc.ne.eval s.flags <;> simp [branch]
  split <;> simp_all

private theorem endpoint_image_patch {initial s : Cpu} {a : Val} (byte : BitVec 8)
    (peer : Peer initial a) (valid : (endpointText initial.rip).Valid) :
    Discv5.ShellEndpoint.X86_64.memoryImage .linux (endpointBase initial.rip) (patch s a byte).mem =
      Discv5.ShellEndpoint.X86_64.memoryImage .linux (endpointBase initial.rip) s.mem := by
  unfold Discv5.ShellEndpoint.X86_64.memoryImage
  apply List.map_congr_left
  intro j member
  apply congrArg UInt8.ofBitVec
  apply patch_outside
  intro same
  exact peer.1 (.inr (.inr (same ▸ Discv5.Bucket.X86_64.offset_in valid (List.mem_range.mp member))))

theorem endpoint_fetch_patch {initial s : Cpu} {a : Val} (byte : BitVec 8)
    (peer : Peer initial a) (valid : (endpointText initial.rip).Valid) :
    Discv5.ShellEndpoint.X86_64.fetch .linux (endpointBase initial.rip) (patch s a byte) =
      Discv5.ShellEndpoint.X86_64.fetch .linux (endpointBase initial.rip) s := by
  unfold Discv5.ShellEndpoint.X86_64.fetch
  change (if _ then Discv5.ShellEndpoint.X86_64.decode
    ((Discv5.ShellEndpoint.X86_64.memoryImage .linux (endpointBase initial.rip) (patch s a byte).mem).drop _)
    else none) = _
  rw [endpoint_image_patch byte peer valid]
  rfl

theorem endpoint_run_patch {initial s t : Cpu} {a stop : Val} {trace}
    (byte : BitVec 8) (peer : Peer initial a) (valid : (endpointText initial.rip).Valid)
    (run : Discv5.ShellEndpoint.X86_64.Completed .linux (endpointBase initial.rip) stop s trace t)
    (inside : TraceWithin initial (trace.map .endpoint)) :
    Discv5.ShellEndpoint.X86_64.Completed .linux (endpointBase initial.rip) stop
      (patch s a byte) trace (patch t a byte) := by
  induction run with
  | returned atReturn => exact .returned atReturn
  | @next s final instr tail live away fetched suffix ih =>
    have front : (Observation.endpoint (Discv5.ShellEndpoint.X86_64.observe s instr)).Within initial :=
      inside _ (by simp)
    obtain ⟨rd, wr⟩ := front.2.peer peer
    have nextFound : Discv5.ShellEndpoint.X86_64.fetch .linux (endpointBase initial.rip) (patch s a byte) = some instr :=
      (endpoint_fetch_patch byte peer valid).trans fetched
    have newRun := ih (fun obs listed => inside obs (by simp only [List.map_cons, List.mem_cons]; exact .inr listed))
    unfold Discv5.ShellEndpoint.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · obtain ⟨obsEq, stepEq⟩ := patch_endpoint_instruction s instr a byte _ fetched live rd wr
      have stepRun := Discv5.ShellEndpoint.X86_64.Completed.next (s := patch s a byte) live away nextFound (stepEq.symm ▸ newRun)
      rwa [obsEq] at stepRun
    · cases fetched

theorem endpoint_segment_patch {initial s t : Cpu} {a stop : Val} {trace}
    (byte : BitVec 8) (peer : Peer initial a) (valid : (endpointText initial.rip).Valid)
    (run : Discv5.ShellEndpoint.X86_64.Segment .linux (endpointBase initial.rip) stop s trace t)
    (inside : TraceWithin initial (trace.map .endpoint)) :
    Discv5.ShellEndpoint.X86_64.Segment .linux (endpointBase initial.rip) stop
      (patch s a byte) trace (patch t a byte) := by
  induction run with
  | nil => exact .nil _
  | @next s final instr tail live away fetched suffix ih =>
    have front : (Observation.endpoint (Discv5.ShellEndpoint.X86_64.observe s instr)).Within initial :=
      inside _ (by simp)
    obtain ⟨rd, wr⟩ := front.2.peer peer
    have nextFound : Discv5.ShellEndpoint.X86_64.fetch .linux (endpointBase initial.rip) (patch s a byte) = some instr :=
      (endpoint_fetch_patch byte peer valid).trans fetched
    have newRun := ih (fun obs listed => inside obs (by simp only [List.map_cons, List.mem_cons]; exact .inr listed))
    unfold Discv5.ShellEndpoint.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · obtain ⟨obsEq, stepEq⟩ := patch_endpoint_instruction s instr a byte _ fetched live rd wr
      have stepRun := Discv5.ShellEndpoint.X86_64.Segment.next (s := patch s a byte) live away nextFound (stepEq.symm ▸ newRun)
      rwa [obsEq] at stepRun
    · cases fetched

local macro "clock_user_patch_finish" s:ident a:ident byte:ident rd:ident live:ident image:ident : tactic =>
  `(tactic| (
    all_goals
      have imageProof := $image
      cases imageProof
    all_goals
      let cpu := $s
      let addr := $a
      let value := $byte
      have granted := $rd
      have running := $live
      refine ⟨rfl, ?_⟩
      have read (p k) (eq : (Discv5.ShellNow.X86_64.Linux.userEvent cpu _).read = some (p,k)) :
          (patchMemory cpu.mem addr value).readN p k = cpu.mem.readN p k :=
        patch_readN _ _ _ _ _ (granted p k eq)
      dsimp only [cpu, addr, value] at read
      simp [Discv5.ShellNow.X86_64.Linux.userEvent] at read
      simp [step, running, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked, Cpu.setRip, Cpu.setReg,
        Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
        Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
        Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked, Cpu.halt, Cpu.setMdPair, Cpu.mdHi,
        patch, Mem.readSize, Mem.writeSize, Size.bytes, read]
      <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, patch]) | rfl)
  ))

private theorem clock_user_patch_block0 (i : Discv5.ShellNow.X86_64.Linux.Slot) (s : Cpu) (instr : Instr)
    (a : Val) (byte : BitVec 8)
    (image : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr) (live : s.ms = none)
    (rd : ∀ p n, (Discv5.ShellNow.X86_64.Linux.userEvent s i).read = some (p,n) →
      ∀ j < n, a ≠ p + BitVec.ofNat 64 j) (lo : 0 ≤ i.val) (hi : i.val < 4) :
    Discv5.ShellNow.X86_64.Linux.userEvent (patch s a byte) i =
      Discv5.ShellNow.X86_64.Linux.userEvent s i ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, bound⟩ := i
  simp only at lo hi
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases choices with rfl | rfl | rfl | rfl
  clock_user_patch_finish s a byte rd live image

private theorem clock_user_patch_block1 (i : Discv5.ShellNow.X86_64.Linux.Slot) (s : Cpu) (instr : Instr)
    (a : Val) (byte : BitVec 8)
    (image : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr) (live : s.ms = none)
    (rd : ∀ p n, (Discv5.ShellNow.X86_64.Linux.userEvent s i).read = some (p,n) →
      ∀ j < n, a ≠ p + BitVec.ofNat 64 j) (lo : 4 ≤ i.val) (hi : i.val < 9) :
    Discv5.ShellNow.X86_64.Linux.userEvent (patch s a byte) i =
      Discv5.ShellNow.X86_64.Linux.userEvent s i ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, bound⟩ := i
  simp only at lo hi
  have choices : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl
  clock_user_patch_finish s a byte rd live image

private theorem clock_user_patch_block2 (i : Discv5.ShellNow.X86_64.Linux.Slot) (s : Cpu) (instr : Instr)
    (a : Val) (byte : BitVec 8)
    (image : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr) (live : s.ms = none)
    (rd : ∀ p n, (Discv5.ShellNow.X86_64.Linux.userEvent s i).read = some (p,n) →
      ∀ j < n, a ≠ p + BitVec.ofNat 64 j) (lo : 9 ≤ i.val) (hi : i.val < 10) :
    Discv5.ShellNow.X86_64.Linux.userEvent (patch s a byte) i =
      Discv5.ShellNow.X86_64.Linux.userEvent s i ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, bound⟩ := i
  simp only at lo hi
  have choices : n = 9 := by omega
  rcases choices with rfl
  clock_user_patch_finish s a byte rd live image

private theorem clock_user_patch_block3 (i : Discv5.ShellNow.X86_64.Linux.Slot) (s : Cpu) (instr : Instr)
    (a : Val) (byte : BitVec 8)
    (image : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr) (live : s.ms = none)
    (rd : ∀ p n, (Discv5.ShellNow.X86_64.Linux.userEvent s i).read = some (p,n) →
      ∀ j < n, a ≠ p + BitVec.ofNat 64 j) (lo : 10 ≤ i.val) (hi : i.val < 12) :
    Discv5.ShellNow.X86_64.Linux.userEvent (patch s a byte) i =
      Discv5.ShellNow.X86_64.Linux.userEvent s i ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, bound⟩ := i
  simp only at lo hi
  have choices : n = 10 ∨ n = 11 := by omega
  rcases choices with rfl | rfl
  clock_user_patch_finish s a byte rd live image

-- Keep the immediate polymorphic so replay never reduces the literal
-- through the implementation of 32-bit register writes.
private theorem clock_user_patch_immediate (s : Cpu) (a : Val) (byte : BitVec 8)
    (value : Val) (live : s.ms = none) :
    step ⟨.mov .d (.reg .r8) (.imm value), 6⟩ (patch s a byte) =
      patch (step ⟨.mov .d (.reg .r8) (.imm value), 6⟩ s) a byte := by
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.setRip, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand, Regs.set, Value.writeView, patch]

private theorem clock_user_patch_block4 (i : Discv5.ShellNow.X86_64.Linux.Slot) (s : Cpu) (instr : Instr)
    (a : Val) (byte : BitVec 8)
    (image : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr) (live : s.ms = none)
    (rd : ∀ p n, (Discv5.ShellNow.X86_64.Linux.userEvent s i).read = some (p,n) →
      ∀ j < n, a ≠ p + BitVec.ofNat 64 j) (lo : 12 ≤ i.val) (hi : i.val < 13) :
    Discv5.ShellNow.X86_64.Linux.userEvent (patch s a byte) i =
      Discv5.ShellNow.X86_64.Linux.userEvent s i ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, bound⟩ := i
  simp only at lo hi
  have choices : n = 12 := by omega
  rcases choices with rfl
  cases image
  exact ⟨rfl, clock_user_patch_immediate s a byte 1000000 live⟩

private theorem clock_user_patch_block5 (i : Discv5.ShellNow.X86_64.Linux.Slot) (s : Cpu) (instr : Instr)
    (a : Val) (byte : BitVec 8)
    (image : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr) (live : s.ms = none)
    (rd : ∀ p n, (Discv5.ShellNow.X86_64.Linux.userEvent s i).read = some (p,n) →
      ∀ j < n, a ≠ p + BitVec.ofNat 64 j) (lo : 13 ≤ i.val) (hi : i.val < 17) :
    Discv5.ShellNow.X86_64.Linux.userEvent (patch s a byte) i =
      Discv5.ShellNow.X86_64.Linux.userEvent s i ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, bound⟩ := i
  simp only at lo hi
  have choices : n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  rcases choices with rfl | rfl | rfl | rfl
  clock_user_patch_finish s a byte rd live image

theorem clock_user_patch (i : Discv5.ShellNow.X86_64.Linux.Slot) (s : Cpu) (instr : Instr)
    (a : Val) (byte : BitVec 8)
    (image : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr) (live : s.ms = none)
    (rd : ∀ p n, (Discv5.ShellNow.X86_64.Linux.userEvent s i).read = some (p,n) →
      ∀ j < n, a ≠ p + BitVec.ofNat 64 j) :
    Discv5.ShellNow.X86_64.Linux.userEvent (patch s a byte) i =
      Discv5.ShellNow.X86_64.Linux.userEvent s i ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  have top := i.isLt
  by_cases block0 : i.val < 4
  · exact clock_user_patch_block0 i s instr a byte image live rd (by omega) block0
  by_cases block1 : i.val < 9
  · exact clock_user_patch_block1 i s instr a byte image live rd (by omega) block1
  by_cases block2 : i.val < 10
  · exact clock_user_patch_block2 i s instr a byte image live rd (by omega) block2
  by_cases block3 : i.val < 12
  · exact clock_user_patch_block3 i s instr a byte image live rd (by omega) block3
  by_cases block4 : i.val < 13
  · exact clock_user_patch_block4 i s instr a byte image live rd (by omega) block4
  exact clock_user_patch_block5 i s instr a byte image live rd (by omega) (by omega)

theorem patch_fetch_span {initial s : Cpu} {a : Val} {n : Nat}
    (byte : BitVec 8) (peer : Peer initial a) (code : FetchWithin initial s.rip n) :
    fetch (patch s a byte) n = fetch s n := by
  unfold fetch
  apply List.map_congr_left
  intro i listed
  apply congrArg UInt8.ofBitVec
  apply patch_outside
  intro same
  exact peer.1 (same ▸ code i (List.mem_range.mp listed))

private theorem clock_partial_patch (m : Mem) (p a : Val) (byte : BitVec 8)
    (writes : List (Fin 16 × BitVec 8))
    (apart : ∀ i ∈ writes, a ≠ p + BitVec.ofNat 64 i.1.val) :
    (writes.foldl (fun data (i,b) => data.write (p + BitVec.ofNat 64 i.val) b) (patchMemory m a byte)) =
      patchMemory (writes.foldl (fun data (i,b) => data.write (p + BitVec.ofNat 64 i.val) b) m) a byte := by
  induction writes generalizing m with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.foldl_cons]
    rw [patch_write_byte _ _ _ _ _ (apart entry (by simp))]
    exact ih _ (fun i listed => apart i (by simp [listed]))

theorem clock_completion_patch {initial s : Cpu} {a : Val}
    (c : Discv5.ShellNow.X86_64.Linux.ClockCompletion) (byte : BitVec 8)
    (peer : Peer initial a)
    (inside : (Observation.clock (Discv5.ShellNow.X86_64.Linux.clockEvent s c)).Within initial) :
    Discv5.ShellNow.X86_64.Linux.completeClock c (patch s a byte) =
      patch (Discv5.ShellNow.X86_64.Linux.completeClock c s) a byte := by
  have away (i : Fin 16) (listed : i ∈ c.writeOffsets) :
      a ≠ s.regs.rsi + BitVec.ofNat 64 i.val := by
    intro eq
    apply peer.2.2
    rw [eq]
    exact inside.2.2 _ (List.mem_map.mpr ⟨i, listed, rfl⟩)
  have memEq : c.writeMemory s.regs.rsi (patchMemory s.mem a byte) =
      patchMemory (c.writeMemory s.regs.rsi s.mem) a byte := by
    cases c with
    | sample v saved =>
      have low (j : Nat) (fit : j < 8) : a ≠ s.regs.rsi + BitVec.ofNat 64 j :=
        away ⟨j, by omega⟩ (by simp [Discv5.ShellNow.X86_64.Linux.ClockCompletion.writeOffsets])
      have high (j : Nat) (fit : j < 8) : a ≠ s.regs.rsi + 8 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]
        change a ≠ s.regs.rsi + (BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
        rw [← BitVec.ofNat_add]
        exact away ⟨8+j, by omega⟩ (by simp [Discv5.ShellNow.X86_64.Linux.ClockCompletion.writeOffsets])
      simp only [Discv5.ShellNow.X86_64.Linux.ClockCompletion.writeMemory, Mem.writeSize, Size.bytes]
      rw [patch_writeN _ _ _ _ _ _ low, patch_writeN _ _ _ _ _ _ high]
    | error errno positive bounded writes saved =>
      apply clock_partial_patch
      intro i listed
      exact away i.1 (List.mem_map.mpr ⟨i, listed, rfl⟩)
  simp only [Discv5.ShellNow.X86_64.Linux.completeClock, patch]
  rw [memEq]

private theorem patch_clock_fetch {initial s : Cpu} {a : Val} {n : Nat}
    (byte : BitVec 8) (peer : Peer initial a) (code : FetchWithin initial s.rip n) :
    Discv5.ShellNow.X86_64.Linux.fetch (patch s a byte) n =
      Discv5.ShellNow.X86_64.Linux.fetch s n := by
  unfold Discv5.ShellNow.X86_64.Linux.fetch
  apply List.map_congr_left
  intro i listed
  apply congrArg (fun b : BitVec 8 => UInt8.ofNat b.toNat)
  apply patch_outside
  intro same
  exact peer.1 (same ▸ code i (List.mem_range.mp listed))

theorem clock_replay_patch {initial s t : Cpu} {a base stack stop : Val} {trace}
    {c : Discv5.ShellNow.X86_64.Linux.ClockCompletion}
    (byte : BitVec 8) (peer : Peer initial a)
    (run : Discv5.ShellNow.X86_64.Linux.Replay c base stack stop s trace t)
    (inside : TraceWithin initial (trace.map .clock)) :
    Discv5.ShellNow.X86_64.Linux.Replay c base stack stop
      (patch s a byte) trace (patch t a byte) := by
  induction run with
  | done => exact .done _
  | @ordinary s next final tailTrace i instr live running pc guard bytes decode stepEq tail ih =>
    have evt : (Observation.clock (Discv5.ShellNow.X86_64.Linux.userEvent s i)).Within initial :=
      inside _ (by simp)
    have fetched : Discv5.ShellNow.X86_64.Linux.fetch (patch s a byte) (Discv5.ShellNow.X86_64.Linux.width i) =
        Discv5.ShellNow.X86_64.Linux.fetch s (Discv5.ShellNow.X86_64.Linux.width i) :=
      patch_clock_fetch byte peer evt.1
    have actual := decode
    rw [bytes, Discv5.ShellNow.X86_64.Linux.image_decode] at actual
    have meaning : Discv5.ShellNow.X86_64.Linux.instruction i = .user instr := Option.some.inj actual
    obtain ⟨obsEq, retired⟩ := clock_user_patch i s instr a byte meaning live
      (fun p n eq => peer_input peer (evt.2.1 p n eq))
    have patchedTail := ih (fun obs listed => inside obs (by simp only [List.map_cons, List.mem_cons]; exact .inr listed))
    have advanced : step instr (patch s a byte) = patch next a byte :=
      retired.trans (congrArg (fun k => patch k a byte) stepEq)
    have answer := Discv5.ShellNow.X86_64.Linux.Replay.ordinary (s := patch s a byte) i instr live
      running pc guard (fetched.trans bytes) (fetched.symm ▸ decode) advanced patchedTail
    rwa [obsEq] at answer
  | @clock s final tailTrace live running pc bytes decoded number clockId buffer tail ih =>
    have evt : (Observation.clock (Discv5.ShellNow.X86_64.Linux.clockEvent s c)).Within initial :=
      inside _ (by simp)
    have fetched : Discv5.ShellNow.X86_64.Linux.fetch (patch s a byte) 2 =
        Discv5.ShellNow.X86_64.Linux.fetch s 2 := patch_clock_fetch byte peer evt.1
    have patchedTail := ih (fun obs listed => inside obs (by simp only [List.map_cons, List.mem_cons]; exact .inr listed))
    have stepEq := clock_completion_patch c byte peer evt
    exact Discv5.ShellNow.X86_64.Linux.Replay.clock (s := patch s a byte) live running pc
      (fetched.trans bytes) (fetched.symm ▸ decoded) number clockId buffer (stepEq.symm ▸ patchedTail)

end Discv5.ShellReceive.X86_64.Linux
