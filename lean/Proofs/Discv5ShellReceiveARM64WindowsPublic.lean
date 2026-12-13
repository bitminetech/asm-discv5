import Proofs.Discv5ShellReceiveARM64WindowsCommute
import Proofs.Discv5ShellReceiveARM64LinuxPublicOrdinary

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellNow.ARM64.System (Completion)
open Discv5.ShellReceive.ARM64.Linux (override_readReg64)
open Discv5.ShellSockaddr.ARM64 (observe)
open Discv5.ShellReceive.ARM64.Linux
  (MemoryView PublicView Visible supported_public public_observation apart_suffix)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem read_visible {api table socket deadline owner s p n}
    (entry : Entry api table socket deadline owner) (loan : Reads owner s p n) :
    Visible (event owner).Contains p n := by
  intro i fit privateByte
  obtain ⟨r, member, inside⟩ := loan.1 i fit
  simp only [ownerReads, List.cons_append, List.mem_cons] at member
  rcases member with rfl | rfl | rfl | iat
  · exact entry.separate _ inside privateByte
  · exact entry.immutable _ (by simp [stableData]) _ (by simp [ownerWrites]) _ inside privateByte
  · exact entry.immutable _ (by simp [stableData]) _ (by simp [ownerWrites]) _ inside privateByte
  · simp only [List.nil_append] at iat
    exact entry.immutable _ (by simp [stableData, iat]) _ (by simp [ownerWrites]) _ inside privateByte

theorem mapped_visible {api table socket deadline owner pc instr}
    (entry : Entry api table socket deadline owner)
    (mapped : ImageInstruction owner.pc pc instr) : Visible (event owner).Contains pc 4 := by
  obtain ⟨base, text, member, slot, loc, _⟩ := mapped
  have code : (⟨base, text.length * 4⟩ : Region) ∈ linkedCode owner := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with h | h | h | h <;> cases h <;> simp [linkedCode, codeRegions, body, words,
      pollThunk, receiveThunk, errorThunk, Discv5.Baseline.arm64Image]
  have visible : Visible (event owner).Contains base (text.length * 4) := by
    intro i inside privateByte
    have valid := entry.regionsValid ⟨base, text.length * 4⟩ (by simp [code])
    exact entry.immutable _ (by simp [code]) _ (by simp [ownerWrites]) _
      (Discv5.Bucket.ARM64.offset_in valid inside) privateByte
  rw [loc]
  exact visible.suffix (off := 4 * slot.val) (by have := slot.isLt; omega)

theorem instruction_public {api table socket deadline owner s t instr}
    (entry : Entry api table socket deadline owner)
    (encoded : ImageInstruction owner.pc s.pc instr) (loan : AccessLoan owner s instr)
    (same : PublicView (event owner).Contains s t) :
    observe instr s = observe instr t ∧
      PublicView (event owner).Contains ((program owner.pc).evalInst instr s)
        ((program owner.pc).evalInst instr t) := by
  refine ⟨public_observation same instr, ?_⟩
  have check := encoded.classified
  simp only [classified, Bool.and_eq_true, Bool.or_eq_true] at check
  rcases check.1.1.1.1.1 with supported | branch
  · exact supported_public _ _ _ _ same supported (fun p n seen => read_visible entry (loan.1 p n seen))
  · cases instr <;> try cases branch
    rw [same.replace]
    exact ⟨rfl, same.2⟩

theorem pollCall_public {api table socket deadline owner s t}
    (entry : Entry api table socket deadline owner) (loan : pollLoan owner s)
    (same : PublicView (event owner).Contains s t) : pollCall s = pollCall t := by
  have visible := read_visible entry loan.1
  have descriptor := same.2.read64 (visible.prefix (by decide))
  have flags := same.2.read16 (visible.suffix (off := 8) (by decide))
  change s.mem.read64 (s.readReg64 .x0) = t.mem.read64 (s.readReg64 .x0) at descriptor
  change s.mem.read16 (s.readReg64 .x0 + 8) = t.mem.read16 (s.readReg64 .x0 + 8) at flags
  rw [same.replace]
  simp only [pollCall, override_readReg64, Discv5.ShellReceive.ARM64.Linux.override_mem]
  change PollCall.mk _ _ _ (s.mem.read64 _) (s.mem.read16 _) =
    PollCall.mk _ _ _ (t.mem.read64 _) (t.mem.read16 _)
  rw [descriptor, flags]

theorem receiveCall_public {api table socket deadline owner s t}
    (entry : Entry api table socket deadline owner) (loan : receiveLoan owner s)
    (same : PublicView (event owner).Contains s t) : receiveCall s = receiveCall t := by
  have count := same.2.read32 (read_visible entry loan.2.2.1)
  change s.mem.read32 (s.readReg64 (.gpr 5)) = t.mem.read32 (s.readReg64 (.gpr 5)) at count
  rw [same.replace]
  simp only [receiveCall, override_readReg64, Discv5.ShellReceive.ARM64.Linux.override_mem]
  change ReceiveCall.mk _ _ _ _ _ _ (s.mem.read32 _) =
    ReceiveCall.mk _ _ _ _ _ _ (t.mem.read32 _)
  rw [count]

theorem nativeReturn_public {h : Address → Prop} {s t : State} {m n : Memory}
    (same : PublicView h s t) (memory : MemoryView h m n)
    (c : Completion) (status : BitVec 32) :
    PublicView h (nativeReturn c status m s) (nativeReturn c status n t) := by
  refine ⟨?_, memory⟩
  rw [same.replace]
  rfl

theorem pollMemory_public {api table socket deadline owner s t}
    (entry : Entry api table socket deadline owner) (loan : pollLoan owner s)
    (same : PublicView (event owner).Contains s t) (c : PollCompletion) :
    MemoryView (event owner).Contains (pollMemory c s) (pollMemory c t) := by
  unfold pollMemory
  rw [← pollCall_public entry loan same]
  cases c.revents with
  | none => exact same.2
  | some flags => exact same.2.write16 _ flags

private theorem writtenBytes_public {h : Address → Prop} {m n : Memory} (same : MemoryView h m n)
    (base : Address) (bytes : List (Nat × UInt8)) :
    MemoryView h (writeBytes m base bytes) (writeBytes n base bytes) := by
  induction bytes generalizing m n with
  | nil => exact same
  | cons pair more ih =>
    obtain ⟨i, value⟩ := pair
    exact ih (same.write8 _ _ _ (.inl rfl))

private theorem writtenBytes_hidden {h : Address → Prop} {m : Memory}
    (base : Address) (bytes : List (Nat × UInt8))
    (privateByte : ∀ x ∈ bytes, h (base + BitVec.ofNat 64 x.1)) :
    MemoryView h (writeBytes m base bytes) m := by
  induction bytes generalizing m with
  | nil => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | cons pair more ih =>
    obtain ⟨i, value⟩ := pair
    exact (ih (fun x mem => privateByte x (List.mem_cons_of_mem _ mem))).trans
      (MemoryView.write8_hidden (privateByte (i,value) (by simp)) value.toBitVec)

theorem receiveMemory_public {api table socket deadline owner s t}
    (entry : Entry api table socket deadline owner) (loan : receiveLoan owner s)
    (same : PublicView (event owner).Contains s t) {c d : ReceiveCompletion socket}
    (sender : c.senderPatches = d.senderPatches) (length : c.senderLength = d.senderLength)
    (payload : ∀ i < packetCapacity, (event owner).Contains ((receiveCall s).payload + BitVec.ofNat 64 i)) :
    MemoryView (event owner).Contains (receiveMemory c s) (receiveMemory d t) := by
  have pubCall := receiveCall_public entry loan same
  have left := writtenBytes_hidden (m := s.mem) (receiveCall s).payload c.payloadPatches
    (fun x mem => payload _ (c.payload_offsets x mem))
  have right := writtenBytes_hidden (m := t.mem) (receiveCall s).payload d.payloadPatches
    (fun x mem => payload _ (d.payload_offsets x mem))
  have data := left.trans (same.2.trans right.symm)
  have addr := writtenBytes_public data (receiveCall s).sender (d.senderPatches.map fun (i,b) => (i.val,b))
  unfold receiveMemory
  rw [← pubCall, sender, length]
  cases d.senderLength with
  | none => exact addr
  | some n => exact addr.write32 _ n

end Discv5.ShellReceive.ARM64.Windows
