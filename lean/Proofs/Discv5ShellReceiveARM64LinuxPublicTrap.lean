import Proofs.Discv5ShellReceiveARM64LinuxPublicOrdinary

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

/-- The returned length/status and the kernel sockaddr are public.
The datagram payload and partial failure writes are hidden output. -/
structure ReceivePublic (c d : ReceiveCompletion) : Prop where
  result : c.result = d.result
  sender : c.senderBytes = d.senderBytes
  length : c.senderLength = d.senderLength

inductive PublicEffects : List Effect → List Effect → Prop
  | done : PublicEffects [] []
  | clock {left right} (c : Discv5.ShellNow.ARM64.Linux.Completion) (tail : PublicEffects left right) :
      PublicEffects (.clock c :: left) (.clock c :: right)
  | poll {left right} {c d : PollCall} (reply : PollCompletion) (tail : PublicEffects left right) :
      PublicEffects (.poll c reply :: left) (.poll d reply :: right)
  | receive {left right} {c d : ReceiveCall} {reply other : ReceiveCompletion}
      (same : ReceivePublic reply other) (tail : PublicEffects left right) :
      PublicEffects (.receive c reply :: left) (.receive d other :: right)

theorem poll_public_call {owner s t table socket deadline}
    (entry : Entry table socket deadline owner) (loan : PollLoan owner s)
    (same : PublicView (eventStorage owner).Contains s t) : pollCall s = pollCall t := by
  have m := same.2
  rw [same.replace]
  simp only [pollCall, override_readReg64, override_mem]
  have fd := read_visible entry loan.1
  have events : Visible (eventStorage owner).Contains (s.readReg64 .x0 + 4) 2 := fd.suffix (off := 4) (by decide)
  rw [m.read32 (fd.prefix (by decide)), m.read16 events]
  split
  · rfl
  · rename_i armed
    have timer := read_visible entry (loan.2.2 armed).1
    have hi : Visible (eventStorage owner).Contains (s.readReg64 .x2 + 8) 8 := timer.suffix (off := 8) (by decide)
    rw [m.read64 (timer.prefix (by decide)), m.read64 hi]

theorem receive_public_call {owner s t table socket deadline}
    (entry : Entry table socket deadline owner) (loan : ReceiveLoan owner s)
    (same : PublicView (eventStorage owner).Contains s t) : receiveCall s = receiveCall t := by
  have m := same.2
  rw [same.replace]
  simp only [receiveCall, override_readReg64, override_mem, m.read32 (read_visible entry loan.2.2.1)]

private theorem poll_public_memory {h} {s t : State} (same : PublicView h s t) (c : PollCompletion) :
    MemoryView h (c.memory s) (c.memory t) := by
  have m := same.2
  rw [same.replace]
  simp only [PollCompletion.memory, override_readReg64, override_mem]
  have revents : MemoryView h
      (c.revents.elim s.mem (fun bits => s.mem.write16 (s.readReg64 .x0 + 6) bits))
      (c.revents.elim t.mem (fun bits => t.mem.write16 (s.readReg64 .x0 + 6) bits)) := by
    cases c.revents with
    | none => exact m
    | some bits => exact m.write16 _ bits
  split
  · exact revents
  · cases c.residual with
    | none => exact revents
    | some pair =>
      obtain ⟨sec, ns⟩ := pair
      exact (revents.write64 _ sec).write64 _ ns

theorem poll_public_return {h} {s t : State} (same : PublicView h s t) (c : PollCompletion) :
    PublicView h (returnFromTrap s c.result (c.memory s)) (returnFromTrap t c.result (c.memory t)) := by
  refine ⟨?_, poll_public_memory same c⟩
  have equal := same.replace
  rw [equal]
  rfl

private theorem hidden_fold {α} {h : Address → Prop} (data : List α) (m : Memory)
    (addr : α → Address) (byte : α → BitVec 8)
    (hidden : ∀ el ∈ data, h (addr el)) :
    MemoryView h (data.foldl (fun mem el => mem.write8 (addr el) (byte el)) m) m := by
  induction data generalizing m with
  | nil => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | cons element tail ih =>
    exact (ih _ (fun el member => hidden el (by simp [member]))).trans
      (MemoryView.write8_hidden (hidden element (by simp)) (byte element))

private theorem partial_public {h} {m n : Memory} {capacity : Nat}
    (same : MemoryView h m n) (address : Address) (bytes : List (Fin capacity × UInt8)) :
    MemoryView h (writePartial m address bytes) (writePartial n address bytes) := by
  unfold writePartial
  induction bytes generalizing m n with
  | nil => exact same
  | cons item rest ih =>
    exact ih (same.write8 _ _ _ (.inl rfl))

private def payload (reply : ReceiveReply) (mem : Memory) (addr : Address) : Memory :=
  match reply with
  | .transferred data =>
    ((data.bytes.take packetCapacity).zipIdx).foldl
      (fun m (i : UInt8 × Nat) => m.write8 (addr + BitVec.ofNat 64 i.2) i.1.toBitVec) mem
  | .oversized _ => mem
  | .failed _ writes => writePartial mem addr writes

private theorem payload_hidden {h : Address → Prop} (reply : ReceiveReply) (m : Memory) (p : Address)
    (hidden : ∀ j < packetCapacity, h (p + BitVec.ofNat 64 j)) :
    MemoryView h (payload reply m p) m := by
  cases reply with
  | oversized => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | failed _ bytes =>
    exact hidden_fold bytes m (fun el => p + BitVec.ofNat 64 el.1.val) (fun el => el.2.toBitVec)
      (fun el _ => hidden el.1.val el.1.isLt)
  | transferred dg =>
    apply hidden_fold
    rintro ⟨byte, i⟩ member
    have found := List.mk_mem_zipIdx_iff_getElem?.mp member
    have fits := (List.getElem?_eq_some_iff.mp found).1
    exact hidden i (Nat.lt_of_lt_of_le fits (List.length_take_le _ _))

theorem receive_public_return {owner s t table socket deadline c d}
    (entry : Entry table socket deadline owner) (loan : ReceiveLoan owner s)
    (same : PublicView (eventStorage owner).Contains s t) (replies : ReceivePublic c d) :
    PublicView (eventStorage owner).Contains (returnFromTrap s c.result (c.memory s))
      (returnFromTrap t d.result (d.memory t)) := by
  have override := same.replace
  refine ⟨?_, ?_⟩
  · rw [override, ← replies.result]
    rfl
  have hidden (j : Nat) (fit : j < packetCapacity) :
      (eventStorage owner).Contains (s.readReg64 .x1 + BitVec.ofNat 64 j) := by
    rw [loan.2.2.2.2]
    exact offset_span (entry.regions (eventStorage owner) (by simp [writableRegions]))
      (off := 56) (width := packetCapacity) (by change 56 + packetCapacity ≤ eventCapacity; decide) j fit
  have data := (payload_hidden c.reply s.mem _ hidden).trans
    (same.2.trans (payload_hidden d.reply t.mem _ hidden).symm)
  change MemoryView _ (c.memory s) (d.memory t)
  unfold ReceiveCompletion.memory
  rw [override, show d.senderBytes = c.senderBytes from replies.sender.symm,
    show d.senderLength = c.senderLength from replies.length.symm]
  have others := partial_public data (s.readReg64 (.gpr 4)) c.senderBytes
  change MemoryView _ (c.senderLength.elim
      (writePartial (payload c.reply s.mem (s.readReg64 .x1)) (s.readReg64 (.gpr 4)) c.senderBytes)
        (fun len => (writePartial (payload c.reply s.mem (s.readReg64 .x1)) (s.readReg64 (.gpr 4)) c.senderBytes).write32 (s.readReg64 (.gpr 5)) len))
    (c.senderLength.elim
      (writePartial (payload d.reply t.mem (s.readReg64 .x1)) (s.readReg64 (.gpr 4)) c.senderBytes)
        (fun len => (writePartial (payload d.reply t.mem (s.readReg64 .x1)) (s.readReg64 (.gpr 4)) c.senderBytes).write32 (s.readReg64 (.gpr 5)) len))
  cases c.senderLength with
  | none => exact others
  | some len => exact others.write32 _ len

end Discv5.ShellReceive.ARM64.Linux
