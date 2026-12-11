import Proofs.Discv5ShellReceiveX86_64LinuxPublicReplay

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

def HidesOutput (h : Val → Bool) (s : Cpu) : Prop :=
  ∀ a, (eventRegion s).Contains a → h a = true

/-- Sender address and returned length are public UDP metadata. Payload bytes
and permitted partial payload writes remain confined to the output loan. -/
structure ReceivePublic (first second : ReceiveCompletion) : Prop where
  status : first.register = second.register
  nativeSender : first.senderBytes = second.senderBytes
  senderLength : first.reportedSenderLength = second.reportedSenderLength
  returnFlags : first.savedFlags = second.savedFlags

inductive EffectsMatch : List Effect → List Effect → Prop where
  | done : EffectsMatch [] []
  | clock {left right} (c : Discv5.ShellNow.X86_64.Linux.ClockCompletion) :
      EffectsMatch left right → EffectsMatch (.clock c :: left) (.clock c :: right)
  | poll {left right} (call : PollCall) (c : PollCompletion) :
      EffectsMatch left right → EffectsMatch (.poll call c :: left) (.poll call c :: right)
  | receive {left right lc rc} (call : RecvCall) (same : ReceivePublic lc rc) :
      EffectsMatch left right → EffectsMatch (.receive call lc :: left) (.receive call rc :: right)

private theorem erase_hidden_fold {α : Type} (h : Val → Bool)
    (writes : List α) (address : α → Val) (byte : α → BitVec 8) (m : Mem)
    (covered : ∀ item ∈ writes, h (address item) = true) :
    eraseMemory h (writes.foldl (fun data el => data.write (address el) (byte el)) m) = eraseMemory h m := by
  induction writes generalizing m with
  | nil => rfl
  | cons el rest ih =>
    simp only [List.foldl_cons]
    exact (ih _ (fun item present => covered item (List.mem_cons.mpr (.inr present)))).trans
      (eraseMemory_hidden_write h m _ _ (covered el (by simp)))

private theorem zip_index_bound {α : Type} (items : List α) (start : Nat) (entry : α × Nat)
    (listed : entry ∈ items.zipIdx start) : entry.2 < start + items.length := by
  induction items generalizing start with
  | nil => simp at listed
  | cons head rest ih =>
    simp only [List.zipIdx_cons, List.mem_cons] at listed
    rcases listed with rfl | tail
    · simp
    · have bound := ih (start + 1) tail
      simp only [List.length_cons]; omega

private theorem payload_erased (h : Val → Bool) (m : Mem) (p : Val)
    (reply : ReceiveReply)
    (hidden : ∀ i < packetCapacity, h (p + BitVec.ofNat 64 i) = true) :
    eraseMemory h (match reply with
      | .transferred d => writeBytes m p (d.bytes.take packetCapacity)
      | .oversized _ => m
      | .failed _ writes => writePartial m p writes) = eraseMemory h m := by
  cases reply with
  | oversized => rfl
  | transferred packet =>
    unfold writeBytes
    apply erase_hidden_fold
    intro entry present
    have fit : entry.2 < (packet.bytes.take packetCapacity).length := by
      simpa using zip_index_bound (packet.bytes.take packetCapacity) 0 entry present
    exact hidden entry.2 (by rw [List.length_take] at fit; omega)
  | failed errno writes =>
    unfold writePartial
    apply erase_hidden_fold
    intro entry _
    exact hidden entry.1.val entry.1.isLt

private theorem partial_erased {h : Val → Bool} {m n : Mem} {capacity : Nat}
    (same : eraseMemory h m = eraseMemory h n) (p : Val) (bytes : List (Fin capacity × UInt8)) :
    eraseMemory h (writePartial m p bytes) = eraseMemory h (writePartial n p bytes) :=
  eraseMemory_fold h bytes (fun el => p + BitVec.ofNat 64 el.1.val) (fun el => el.2.toBitVec) same

theorem recv_complete_erased {h : Val → Bool} {s : Cpu} {m : Mem} {c d : ReceiveCompletion}
    (same : eraseMemory h m = eraseMemory h s.mem) (metadata : ReceivePublic c d)
    (hidden : ∀ i < packetCapacity, h (s.regs.rsi + BitVec.ofNat 64 i) = true) :
    erase h (returnFromTrap {s with mem := m} d.register d.savedFlags (d.write {s with mem := m})) =
      erase h (returnFromTrap s c.register c.savedFlags (c.write s)) := by
  let input (inputMem : Mem) (r : ReceiveReply) : Mem :=
    match r with
    | .transferred packet => writeBytes inputMem s.regs.rsi (packet.bytes.take packetCapacity)
    | .oversized _ => inputMem
    | .failed _ bytes => writePartial inputMem s.regs.rsi bytes
  have payload : eraseMemory h (input m d.reply) = eraseMemory h (input s.mem c.reply) :=
    (payload_erased h m _ d.reply hidden).trans (same.trans (payload_erased h s.mem _ c.reply hidden).symm)
  have sender := partial_erased payload s.regs.r8 c.senderBytes
  have writeback : eraseMemory h (d.write {s with mem := m}) = eraseMemory h (c.write s) := by
    change eraseMemory h (d.reportedSenderLength.elim (writePartial (input m d.reply) s.regs.r8 d.senderBytes)
      (fun len => (writePartial (input m d.reply) s.regs.r8 d.senderBytes).writeSize .d s.regs.r9 (len.zeroExtend 64))) =
      eraseMemory h (c.reportedSenderLength.elim (writePartial (input s.mem c.reply) s.regs.r8 c.senderBytes)
      (fun len => (writePartial (input s.mem c.reply) s.regs.r8 c.senderBytes).writeSize .d s.regs.r9 (len.zeroExtend 64)))
    rw [← metadata.nativeSender, ← metadata.senderLength]
    cases c.reportedSenderLength with
    | none => exact sender
    | some len => exact eraseMemory_writeN h _ _ sender s.regs.r9 (len.zeroExtend 64) 4
  unfold erase returnFromTrap
  simp only [metadata.status, metadata.returnFlags] at *
  rw [writeback]

theorem poll_complete_erased {h : Val → Bool} {s : Cpu} {m : Mem}
    (same : eraseMemory h m = eraseMemory h s.mem) (c : PollCompletion) :
    erase h (returnFromTrap {s with mem := m} c.register c.savedFlags (c.write {s with mem := m})) =
      erase h (returnFromTrap s c.register c.savedFlags (c.write s)) := by
  let input (inputMem : Mem) := c.revents.elim inputMem fun bits =>
    inputMem.writeSize .w (s.regs.rdi + 6) (bits.zeroExtend 64)
  have placed : eraseMemory h (input m) = eraseMemory h (input s.mem) := by
    unfold input
    cases c.revents with
    | none => exact same
    | some bits => exact eraseMemory_writeN h _ _ same _ (bits.zeroExtend 64) 2
  have writeback : eraseMemory h (c.write {s with mem := m}) = eraseMemory h (c.write s) := by
    let residual (base : Mem) := c.residual.elim base fun (seconds, nanos) =>
      (base.writeSize .q s.regs.rdx seconds).writeSize .q (s.regs.rdx + 8) nanos
    change eraseMemory h (if s.regs.rdx = 0 then input m else residual (input m)) =
      eraseMemory h (if s.regs.rdx = 0 then input s.mem else residual (input s.mem))
    by_cases armed : s.regs.rdx = 0
    · simpa only [if_pos armed] using placed
    · simp only [if_neg armed]
      unfold residual
      cases reply : c.residual with
      | none => exact placed
      | some pair =>
        obtain ⟨seconds, nanos⟩ := pair
        simp only [Option.elim, Mem.writeSize, Size.bytes]
        have low := eraseMemory_writeN h (input m) (input s.mem) placed s.regs.rdx seconds 8
        exact eraseMemory_writeN h _ _ low (s.regs.rdx + 8) nanos 8
  let out := returnFromTrap s c.register c.savedFlags (c.write s)
  change {out with mem := eraseMemory h (c.write {s with mem := m})} =
      {out with mem := eraseMemory h (c.write s)}
  rw [writeback]

end Discv5.ShellReceive.X86_64.Linux
