
import Proofs.Discv5ShellReceiveX86_64LinuxDeliver
import Proofs.Discv5ShellReceiveX86_64LinuxAccess
import Proofs.Discv5ShellSendX86_64LinuxPeerMemory

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.ShellSend.X86_64.Linux (patchMemory patch_outside patch_readN patch_writeN)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def Peer (s : Cpu) (address : Val) : Prop :=
  ¬ Code s address ∧ ¬ Reads s address ∧ ¬ Writes s address

def patch (s : Cpu) (address : Val) (byte : BitVec 8) : Cpu :=
  {s with mem := patchMemory s.mem address byte}

theorem peer_input {s : Cpu} {a : Val} (peer : Peer s a)
    {base : Val} {n : Nat} (region : ∀ i < n, Reads s (base + BitVec.ofNat 64 i)) :
    ∀ i < n, a ≠ base + BitVec.ofNat 64 i := by
  intro i fit same
  exact peer.2.1 (same ▸ region i fit)

theorem peer_output {s : Cpu} {a : Val} (peer : Peer s a)
    {base : Val} {n : Nat} (region : ∀ i < n, Writes s (base + BitVec.ofNat 64 i)) :
    ∀ i < n, a ≠ base + BitVec.ofNat 64 i := by
  intro i fit same
  exact peer.2.2 (same ▸ region i fit)

theorem peer_return {g table socket deadline s a} (e : Entry g table socket deadline s)
    (peer : Peer s a) (b : BitVec 8) :
    continuation (patch s a b) = continuation s := by
  apply patch_readN
  apply peer_input peer
  intro i fit
  right
  left
  exact Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp)) fit

theorem peer_loaded {s : Cpu} {a : Val} (peer : Peer s a) (b : BitVec 8)
    {base : Val} {image : List UInt8} (loaded : Loaded s.mem base image)
    (code : ∀ i < image.length, Code s (base + BitVec.ofNat 64 i)) :
    Loaded (patch s a b).mem base image := by
  intro i fit
  change (patchMemory s.mem a b).read _ = _
  rw [patch_outside]
  · exact loaded i fit
  · intro same
    exact peer.1 (same ▸ code i fit)

theorem peer_entry {g table socket deadline s a} (e : Entry g table socket deadline s)
    (peer : Peer s a) (b : BitVec 8) : Entry g table socket deadline (patch s a b) := by
  have ret := peer_return e peer b
  refine { e with
    loaded := peer_loaded peer b e.loaded ?_
    clockLoaded := peer_loaded peer b e.clockLoaded ?_
    endpointLoaded := peer_loaded peer b e.endpointLoaded ?_
    socketEncoding := ?_
    deadlineEncoding := ?_
    resume := ?_
    returnOutside := ?_ }
  · intro i fit
    exact .inl (Discv5.Bucket.X86_64.offset_in e.codeValid fit)
  · intro i fit
    exact .inr (.inl (Discv5.Bucket.X86_64.offset_in e.clockCodeValid fit))
  · intro i fit
    exact .inr (.inr (Discv5.Bucket.X86_64.offset_in e.endpointCodeValid fit))
  · simpa only [ret] using e.resume
  · simpa only [ret] using e.returnOutside
  · change (patchMemory s.mem a b).readSize .q s.regs.rdi = _
    rw [← e.socketEncoding]
    apply patch_readN
    apply peer_input peer
    intro i fit
    exact .inr (.inr (.inl (Discv5.Bucket.X86_64.offset_in
      (e.regionsValid _ (by simp)) (show i < 64 by change i < 8 at fit; omega))))
  · change (patchMemory s.mem a b).readSize .q s.regs.rsi = _
    rw [← e.deadlineEncoding]
    apply patch_readN
    apply peer_input peer
    intro i fit
    exact .inr (.inr (.inr (Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp)) fit)))

theorem peer_fetch {base : Val} {u : Cpu} {a : Val} {i : Slot}
    (pc : u.rip = pcAt base i) (valid : (text base).Valid)
    (peer : ¬ (text base).Contains a) (b : BitVec 8) :
    fetch (patch u a b) widths[i.val]! = fetch u widths[i.val]! := by
  unfold fetch
  apply List.map_congr_left
  intro j member
  have fit : j < widths[i.val]! := List.mem_range.mp member
  have region : (text base).Contains (u.rip + BitVec.ofNat 64 j) := by
    rw [pc, pcAt, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply Discv5.Bucket.X86_64.offset_in valid
    have bound := slot_bounds i
    change offsets[i.val]! + j < image.length
    omega
  have away : u.rip + BitVec.ofNat 64 j ≠ a := by
    intro same
    exact peer (same ▸ region)
  exact congrArg UInt8.ofBitVec (patch_outside _ _ _ _ away)


theorem patch_write_byte (m : Mem) (a p : Val) (b v : BitVec 8) (away : a ≠ p) :
    (patchMemory m a b).write p v = patchMemory (m.write p v) a b := by
  have h := patch_writeN m a p (v.zeroExtend 64) b 1 (by
    intro i fit
    have zero : i = 0 := by omega
    simpa [zero] using away)
  simpa [Mem.writeN] using h

theorem patch_partial {capacity : Nat} (m : Mem) (a p : Val) (b : BitVec 8)
    (writes : List (Fin capacity × UInt8))
    (away : ∀ i < capacity, a ≠ p + BitVec.ofNat 64 i) :
    writePartial (patchMemory m a b) p writes = patchMemory (writePartial m p writes) a b := by
  induction writes generalizing m with
  | nil => rfl
  | cons x rest ih =>
    change writePartial ((patchMemory m a b).write (p + BitVec.ofNat 64 x.1.val) x.2.toBitVec)
      p rest = patchMemory (writePartial (m.write (p + BitVec.ofNat 64 x.1.val) x.2.toBitVec) p rest) a b
    rw [patch_write_byte _ _ _ _ _ (away _ x.1.isLt)]
    exact ih _

private def writeTail (m : Mem) (p : Val) (k : Nat) (bytes : List UInt8) : Mem :=
  (bytes.zipIdx k).foldl (fun data (byte, i) => data.write (p + BitVec.ofNat 64 i) byte.toBitVec) m

theorem patch_payload (m : Mem) (a p : Val) (b : BitVec 8) (bytes : List UInt8) :
    (∀ i < bytes.length, a ≠ p + BitVec.ofNat 64 i) →
    writeBytes (patchMemory m a b) p bytes = patchMemory (writeBytes m p bytes) a b := by
  suffices general : ∀ (m : Mem) (k : Nat),
      (∀ i < bytes.length, a ≠ p + BitVec.ofNat 64 (k+i)) →
      writeTail (patchMemory m a b) p k bytes = patchMemory (writeTail m p k bytes) a b by
    intro away
    exact general _ 0 (by simpa only [Nat.zero_add] using away)
  induction bytes with
  | nil => intro _ _ _; rfl
  | cons value more ih =>
    intro source k outside
    have head := outside 0 (by simp)
    rw [Nat.add_zero] at head
    change writeTail ((patchMemory source a b).write (p + BitVec.ofNat 64 k) value.toBitVec) p (k+1) more =
      patchMemory (writeTail (source.write (p + BitVec.ofNat 64 k) value.toBitVec) p (k+1) more) a b
    rw [patch_write_byte _ _ _ _ _ head]
    apply ih
    intro j fit
    have used := outside (j+1) (by simp; omega)
    simpa only [Nat.add_comm j 1, Nat.add_assoc] using used

theorem poll_write_commutes (u : Cpu) (c : PollCompletion) (a : Val) (b : BitVec 8)
    (events : ∀ i < 2, a ≠ u.regs.rdi + 6 + BitVec.ofNat 64 i)
    (seconds : u.regs.rdx ≠ 0 → ∀ i < 8, a ≠ u.regs.rdx + BitVec.ofNat 64 i)
    (nanos : u.regs.rdx ≠ 0 → ∀ i < 8, a ≠ u.regs.rdx + 8 + BitVec.ofNat 64 i) :
    returnFromTrap (patch u a b) c.register c.savedFlags (c.write (patch u a b)) =
      patch (returnFromTrap u c.register c.savedFlags (c.write u)) a b := by
  have side : c.write (patch u a b) = patchMemory (c.write u) a b := by
    unfold PollCompletion.write
    change (if u.regs.rdx = 0 then _ else _) = _
    cases c.revents with
    | none =>
      by_cases zero : u.regs.rdx = 0
      · simp [zero, patch]
      · rw [if_neg zero, if_neg zero]
        cases c.residual with
        | none => rfl
        | some residual =>
          obtain ⟨sec, ns⟩ := residual
          simp only [Option.elim, patch, Mem.writeSize, Size.bytes]
          rw [patch_writeN _ _ _ _ _ _ (seconds zero), patch_writeN _ _ _ _ _ _ (nanos zero)]
    | some flags =>
      have changed := patch_writeN u.mem a (u.regs.rdi + 6) (flags.zeroExtend 64) b 2 events
      change (if u.regs.rdx = 0 then _ else _) = _
      simp only [Option.elim, patch, Mem.writeSize, Size.bytes, changed]
      by_cases zero : u.regs.rdx = 0
      · simp [zero]
      · rw [if_neg zero, if_neg zero]
        cases c.residual with
        | none => rfl
        | some residual =>
          obtain ⟨sec, ns⟩ := residual
          simp only [Option.elim, Mem.writeSize, Size.bytes]
          rw [patch_writeN _ _ _ _ _ _ (seconds zero), patch_writeN _ _ _ _ _ _ (nanos zero)]
  simp only [returnFromTrap, patch]
  exact congrArg (fun mem => {returnFromTrap u c.register c.savedFlags (c.write u) with mem := mem}) side

theorem recv_write_commutes (u : Cpu) (c : ReceiveCompletion) (a : Val) (b : BitVec 8)
    (buffer : ∀ i < packetCapacity, a ≠ u.regs.rsi + BitVec.ofNat 64 i)
    (sender : ∀ i < senderCapacity, a ≠ u.regs.r8 + BitVec.ofNat 64 i)
    (length : ∀ i < 4, a ≠ u.regs.r9 + BitVec.ofNat 64 i) :
    returnFromTrap (patch u a b) c.register c.savedFlags (c.write (patch u a b)) =
      patch (returnFromTrap u c.register c.savedFlags (c.write u)) a b := by
  have side : c.write (patch u a b) = patchMemory (c.write u) a b := by
    let payload (memory : Mem) :=
      match c.reply with
      | .transferred d => writeBytes memory u.regs.rsi (d.bytes.take packetCapacity)
      | .oversized _ => memory
      | .failed _ writes => writePartial memory u.regs.rsi writes
    have patchedPayload : payload (patchMemory u.mem a b) = patchMemory (payload u.mem) a b := by
      unfold payload
      cases c.reply with
      | transferred datagram =>
        apply patch_payload
        intro i fit
        exact buffer i (Nat.lt_of_lt_of_le fit (by simp only [List.length_take]; exact Nat.min_le_left _ _))
      | oversized packet => rfl
      | failed errno writes => exact patch_partial _ _ _ _ _ buffer
    change c.reportedSenderLength.elim
        (writePartial (payload (patchMemory u.mem a b)) u.regs.r8 c.senderBytes)
        (fun n => (writePartial (payload (patchMemory u.mem a b)) u.regs.r8 c.senderBytes).writeSize .d u.regs.r9 (n.zeroExtend 64)) =
      patchMemory (c.reportedSenderLength.elim
        (writePartial (payload u.mem) u.regs.r8 c.senderBytes)
        (fun n => (writePartial (payload u.mem) u.regs.r8 c.senderBytes).writeSize .d u.regs.r9 (n.zeroExtend 64))) a b
    rw [patchedPayload, patch_partial _ _ _ _ _ sender]
    cases c.reportedSenderLength with
    | none => rfl
    | some word =>
      simp only [Option.elim, Mem.writeSize, Size.bytes]
      rw [patch_writeN _ _ _ _ _ _ length]
  simp only [returnFromTrap, patch]
  exact congrArg (fun mem => {returnFromTrap u c.register c.savedFlags (c.write u) with mem := mem}) side


theorem poll_call_commutes (u : Cpu) (a : Val) (b : BitVec 8)
    (descriptor : ∀ i < 4, a ≠ u.regs.rdi + BitVec.ofNat 64 i)
    (events : ∀ i < 2, a ≠ u.regs.rdi + 4 + BitVec.ofNat 64 i)
    (seconds : u.regs.rdx ≠ 0 → ∀ i < 8, a ≠ u.regs.rdx + BitVec.ofNat 64 i)
    (nanos : u.regs.rdx ≠ 0 → ∀ i < 8, a ≠ u.regs.rdx + 8 + BitVec.ofNat 64 i) :
    pollCall (patch u a b) = pollCall u := by
  simp only [pollCall, patch, Mem.readSize, Size.bytes]
  rw [patch_readN _ _ _ _ _ descriptor, patch_readN _ _ _ _ _ events]
  by_cases none : u.regs.rdx = 0
  · simp [none]
  · rw [if_neg none, if_neg none, patch_readN _ _ _ _ _ (seconds none),
      patch_readN _ _ _ _ _ (nanos none)]

theorem recv_call_commutes (u : Cpu) (a : Val) (b : BitVec 8)
    (length : ∀ i < 4, a ≠ u.regs.r9 + BitVec.ofNat 64 i) :
    recvCall (patch u a b) = recvCall u := by
  simp only [recvCall, patch, Mem.readSize, Size.bytes]
  rw [patch_readN _ _ _ _ _ length]


def ReadOutside (a : Val) (access : Discv5.Action.X86_64.Access) : Prop :=
  ∀ p n, access.read = some (p, n) → ∀ i < n, a ≠ p + BitVec.ofNat 64 i

def WriteOutside (a : Val) (access : Discv5.Action.X86_64.Access) : Prop :=
  ∀ p n, access.write = some (p, n) → ∀ i < n, a ≠ p + BitVec.ofNat 64 i



theorem AccessWithin.peer {s : Cpu} {obs : Discv5.Action.X86_64.Access} {a : Val}
    (inside : AccessWithin s obs) (away : Peer s a) :
    ReadOutside a obs ∧ WriteOutside a obs :=
  ⟨fun p n read => peer_input away (inside.reads p n read),
    fun p n write => peer_output away (inside.writes p n write)⟩

theorem PollArea.commutes {s trap : Cpu} (area : PollArea s trap) (a : Val) (b : BitVec 8)
    (away : Peer s a) (receipt : PollCompletion) :
    pollCall (patch trap a b) = pollCall trap ∧
      returnFromTrap (patch trap a b) receipt.register receipt.savedFlags (receipt.write (patch trap a b)) =
        patch (returnFromTrap trap receipt.register receipt.savedFlags (receipt.write trap)) a b :=
  ⟨poll_call_commutes trap a b (peer_input away area.descriptor) (peer_input away area.events)
    (fun nonnull => peer_input away (fun i fit => (area.timeoutSeconds nonnull i fit).1))
    (fun nonnull => peer_input away (fun i fit => (area.timeoutNanos nonnull i fit).1)),
   poll_write_commutes trap receipt a b (peer_output away area.revents)
    (fun nonnull => peer_output away (fun i fit => (area.timeoutSeconds nonnull i fit).2))
    (fun nonnull => peer_output away (fun i fit => (area.timeoutNanos nonnull i fit).2))⟩

theorem RecvArea.commutes {s trap : Cpu} (area : RecvArea s trap) (a : Val) (b : BitVec 8)
    (away : Peer s a) (receipt : ReceiveCompletion) :
    recvCall (patch trap a b) = recvCall trap ∧
      returnFromTrap (patch trap a b) receipt.register receipt.savedFlags (receipt.write (patch trap a b)) =
        patch (returnFromTrap trap receipt.register receipt.savedFlags (receipt.write trap)) a b :=
  ⟨recv_call_commutes trap a b (peer_input away area.inLength),
    recv_write_commutes trap receipt a b (peer_output away (fun i fit => .inr (area.payload i fit)))
      (peer_output away area.sender) (peer_output away area.outLength)⟩

set_option maxHeartbeats 2200000


local macro "patch_native_step" u:ident a:ident byte:ident rd:ident wr:ident live:ident : tactic =>
  `(tactic| (
    refine ⟨rfl, ?_⟩
    have read (p k) (eq : (observe $u _).read = some (p,k)) :
        (patchMemory ($u).mem $a $byte).readN p k = ($u).mem.readN p k :=
      patch_readN _ _ _ _ _ ($rd p k eq)
    have write (p k) (eq : (observe $u _).write = some (p,k)) (v : Val) :
        (patchMemory ($u).mem $a $byte).writeN p v k = patchMemory (($u).mem.writeN p v k) $a $byte :=
      patch_writeN _ _ _ _ _ _ ($wr p k eq)
    simp [observe, Discv5.ShellSend.X86_64.memoryOperand, Discv5.ShellSend.X86_64.leaOp,
      load, store, lea, signedByte, Ea.addr, Ea.offset, Regs.get, Size.bytes] at read write
    have liveState := $live
    simp (config := { maxSteps := 25000 }) [step, liveState, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked, Cpu.setRip, Cpu.setReg,
      Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked, Cpu.halt, Cpu.setMdPair, Cpu.mdHi,
      Discv5.ShellSend.X86_64.memoryOperand, Discv5.ShellSend.X86_64.leaOp, load, store, lea, signedByte, patch,
      Mem.readSize, Mem.writeSize, Size.bytes, stringIter, repApplies, RepPrefix.terminates, read, write]
    <;> (repeat first | (split <;> simp_all (config := { maxSteps := 25000 }) [Cpu.halt, Cpu.setRipChecked, patch]) | rfl)
  ))



private theorem patch_block0 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 0 ≤ i.val) (high : i.val < 10)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 0 ≤ n at low
  change n < 10 at high
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block1 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 10 ≤ i.val) (high : i.val < 19)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 10 ≤ n at low
  change n < 19 at high
  have options : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨
      n = 18 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block2 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 19 ≤ i.val) (high : i.val < 29)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 19 ≤ n at low
  change n < 29 at high
  have options : n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨
      n = 27 ∨ n = 28 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block3 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 29 ≤ i.val) (high : i.val < 39)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 29 ≤ n at low
  change n < 39 at high
  have options : n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨
      n = 37 ∨ n = 38 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block4 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 39 ≤ i.val) (high : i.val < 49)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 39 ≤ n at low
  change n < 49 at high
  have options : n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨
      n = 47 ∨ n = 48 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block5 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 49 ≤ i.val) (high : i.val < 59)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 49 ≤ n at low
  change n < 59 at high
  have options : n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨
      n = 57 ∨ n = 58 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block6 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 59 ≤ i.val) (high : i.val < 69)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 59 ≤ n at low
  change n < 69 at high
  have options : n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨
      n = 67 ∨ n = 68 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block7 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 69 ≤ i.val) (high : i.val < 73)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 69 ≤ n at low
  change n < 73 at high
  have options : n = 69 ∨ n = 70 ∨ n = 71 ∨ n = 72 := by omega
  rcases options with rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block8 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 73 ≤ i.val) (high : i.val < 74)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 73 ≤ n at low
  change n < 74 at high
  have options : n = 73 := by omega
  rcases options with rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block9 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 74 ≤ i.val) (high : i.val < 80)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 74 ≤ n at low
  change n < 80 at high
  have options : n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block10 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 80 ≤ i.val) (high : i.val < 89)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 80 ≤ n at low
  change n < 89 at high
  have options : n = 80 ∨ n = 81 ∨ n = 82 ∨ n = 83 ∨ n = 84 ∨ n = 85 ∨ n = 86 ∨ n = 87 ∨
      n = 88 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live



theorem patch_user (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (code : decode (bytesAt i) = some (.user instr)) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  have imageEnd : i.val < 89 := i.isLt
  by_cases bound0 : i.val < 10
  · exact patch_block0 i u instr a byte (by omega) bound0 code live rd wr
  by_cases bound1 : i.val < 19
  · exact patch_block1 i u instr a byte (by omega) bound1 code live rd wr
  by_cases bound2 : i.val < 29
  · exact patch_block2 i u instr a byte (by omega) bound2 code live rd wr
  by_cases bound3 : i.val < 39
  · exact patch_block3 i u instr a byte (by omega) bound3 code live rd wr
  by_cases bound4 : i.val < 49
  · exact patch_block4 i u instr a byte (by omega) bound4 code live rd wr
  by_cases bound5 : i.val < 59
  · exact patch_block5 i u instr a byte (by omega) bound5 code live rd wr
  by_cases bound6 : i.val < 69
  · exact patch_block6 i u instr a byte (by omega) bound6 code live rd wr
  by_cases bound7 : i.val < 73
  · exact patch_block7 i u instr a byte (by omega) bound7 code live rd wr
  by_cases bound8 : i.val < 74
  · exact patch_block8 i u instr a byte (by omega) bound8 code live rd wr
  by_cases bound9 : i.val < 80
  · exact patch_block9 i u instr a byte (by omega) bound9 code live rd wr
  exact patch_block10 i u instr a byte (by omega) imageEnd code live rd wr


end Discv5.ShellReceive.X86_64.Linux
