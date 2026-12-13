import Proofs.Discv5ShellReceiveX86_64WindowsInstructionPublic

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellNow.X86_64.Windows (Completion)
open Discv5.ShellReceive.X86_64.Linux
  (erase eraseMemory erase_eq_nonmemory eraseMemory_readN eraseMemory_writeN
    eraseMemory_write eraseMemory_hidden_write)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def hidden (owner : Cpu) (a : Val) : Bool := decide
  ((event owner).base.toNat ≤ a.toNat ∧ a.toNat < (event owner).base.toNat + (event owner).size)

theorem read_visible {api table socket deadline owner g p n}
    (entry : Entry g api table socket deadline owner) (read : Reads g owner p n) :
    ∀ i < n, hidden owner (p + BitVec.ofNat 64 i) = false := by
  intro i fit
  apply decide_eq_false
  intro privateByte
  obtain ⟨r, member, inside⟩ := read.1 i fit
  simp only [ownerReads, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with (rfl | rfl | rfl | rfl) | iat
  · exact entry.separate _ inside privateByte
  · exact entry.immutable _ (by simp [stableData]) _ (by simp [ownerWrites]) _ inside privateByte
  · exact entry.immutable _ (by simp [stableData]) _ (by simp [ownerWrites]) _ inside privateByte
  · exact entry.immutable _ (by simp [stableData]) _ (by simp [ownerWrites]) _ inside privateByte
  · exact entry.immutable _ (by simp [stableData, iat]) _ (by simp [ownerWrites]) _ inside privateByte

private theorem read_slice {h : Val → Bool} {p : Val} {m n k : Nat}
    (away : ∀ i < m, h (p + BitVec.ofNat 64 i) = false) (fit : k + n ≤ m) :
    ∀ i < n, h (p + BitVec.ofNat 64 k + BitVec.ofNat 64 i) = false := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact away _ (by omega)

theorem pollCall_public {g api table socket deadline owner s t}
    (entry : Entry g api table socket deadline owner) (loan : pollLoan g owner s)
    (same : erase (hidden owner) s = erase (hidden owner) t) : pollCall s = pollCall t := by
  have memory := congrArg Cpu.mem same
  have visible := read_visible entry loan.2.1
  have handle := eraseMemory_readN _ _ _ memory s.regs.rcx 8 (fun i fit => visible i (by omega))
  have mask := eraseMemory_readN _ _ _ memory (s.regs.rcx + 8) 2
    (read_slice (k := 8) visible (by decide))
  rw [erase_eq_nonmemory same]
  change PollCall.mk _ _ _ (s.mem.readN _ 8) ((s.mem.readN _ 2).truncate 16) =
    PollCall.mk _ _ _ (t.mem.readN _ 8) ((t.mem.readN _ 2).truncate 16)
  rw [handle, mask]

theorem receiveCall_public {g api table socket deadline owner s t}
    (entry : Entry g api table socket deadline owner) (loan : receiveLoan g owner s)
    (same : erase (hidden owner) s = erase (hidden owner) t) : receiveCall s = receiveCall t := by
  have memory := congrArg Cpu.mem same
  have visible := read_visible entry loan.2.1
  have sender := eraseMemory_readN _ _ _ memory (s.regs.rsp+40) 8 (fun i fit => visible i (by omega))
  have ptr := eraseMemory_readN _ _ _ memory (s.regs.rsp+48) 8 (by
    have slice := read_slice (k := 8) visible (show 8 + 8 ≤ 16 by decide)
    simpa only [show s.regs.rsp+40+BitVec.ofNat 64 8 = s.regs.rsp+48 by bv_decide] using slice)
  have count := eraseMemory_readN _ _ _ memory (receiveCall s).senderLength 4
    (read_visible entry loan.2.2.2.2.1)
  rw [erase_eq_nonmemory same]
  change ReceiveCall.mk _ _ _ _ (s.mem.readN _ 8) (s.mem.readN _ 8)
      ((s.mem.readN (s.mem.readN _ 8) 4).truncate 32) =
    ReceiveCall.mk _ _ _ _ (t.mem.readN _ 8) (t.mem.readN _ 8)
      ((t.mem.readN (t.mem.readN _ 8) 4).truncate 32)
  change s.mem.readN (s.mem.readN (s.regs.rsp+48) 8) 4 =
    t.mem.readN (s.mem.readN (s.regs.rsp+48) 8) 4 at count
  rw [count, sender, ptr]

private theorem home_public {h : Val → Bool} {m n : Mem}
    (same : eraseMemory h m = eraseMemory h n) (rsp : Val) (c : Completion) :
    eraseMemory h (c.writeHome rsp m) = eraseMemory h (c.writeHome rsp n) := by
  unfold Completion.writeHome
  induction c.homeWrites generalizing m n with
  | nil => exact same
  | cons pair more ih =>
    obtain ⟨i, value⟩ := pair
    apply ih
    exact eraseMemory_write _ _ _ same _ _

theorem nativeReturn_public {g api table socket deadline owner s t m n}
    (entry : Entry g api table socket deadline owner) (loan : homeLoan g owner s)
    (same : erase (hidden owner) s = erase (hidden owner) t)
    (memory : eraseMemory (hidden owner) m = eraseMemory (hidden owner) n)
    (c : Completion) (status : BitVec 32) :
    erase (hidden owner) (nativeReturn c status m s) = erase (hidden owner) (nativeReturn c status n t) := by
  have ret := eraseMemory_readN _ _ _ (congrArg Cpu.mem same) s.regs.rsp 8 (read_visible entry loan.1)
  have home := home_public memory s.regs.rsp c
  rw [erase_eq_nonmemory same]
  change s.mem.readSize .q s.regs.rsp = t.mem.readSize .q s.regs.rsp at ret
  simp only [erase, nativeReturn, Completion.finish, home, ret]

theorem pollMemory_public {g api table socket deadline owner s t}
    (entry : Entry g api table socket deadline owner) (loan : pollLoan g owner s)
    (same : erase (hidden owner) s = erase (hidden owner) t) (c : PollCompletion) :
    eraseMemory (hidden owner) (pollMemory c s) = eraseMemory (hidden owner) (pollMemory c t) := by
  have memory := congrArg Cpu.mem same
  unfold pollMemory
  rw [← pollCall_public entry loan same]
  cases c.revents with
  | none => exact memory
  | some flags => exact eraseMemory_writeN _ _ _ memory _ _ 2

private theorem writeBytes_public {h : Val → Bool} {m n : Mem}
    (same : eraseMemory h m = eraseMemory h n) (p : Val) (data : List (Nat × UInt8)) :
    eraseMemory h (writeBytes m p data) = eraseMemory h (writeBytes n p data) := by
  unfold writeBytes
  induction data generalizing m n with
  | nil => exact same
  | cons x rest ih =>
    obtain ⟨i, v⟩ := x
    exact ih (eraseMemory_write _ _ _ same _ _)

private theorem writeBytes_hidden {h : Val → Bool} {m : Mem} (p : Val) (data : List (Nat × UInt8))
    (hiddenByte : ∀ x ∈ data, h (p + BitVec.ofNat 64 x.1) = true) :
    eraseMemory h (writeBytes m p data) = eraseMemory h m := by
  unfold writeBytes
  induction data generalizing m with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨i, v⟩ := x
    exact (ih (fun x mem => hiddenByte x (List.mem_cons_of_mem _ mem))).trans
      (eraseMemory_hidden_write _ _ _ _ (hiddenByte (i,v) (by simp)))

theorem receiveMemory_public {g api table socket deadline owner s t}
    (entry : Entry g api table socket deadline owner) (loan : receiveLoan g owner s)
    (same : erase (hidden owner) s = erase (hidden owner) t) {c d : ReceiveCompletion socket}
    (sender : c.senderPatches = d.senderPatches) (length : c.senderLength = d.senderLength)
    (payload : ∀ i < packetCapacity, (event owner).Contains ((receiveCall s).payload + BitVec.ofNat 64 i)) :
    eraseMemory (hidden owner) (receiveMemory c s) = eraseMemory (hidden owner) (receiveMemory d t) := by
  have pubCall := receiveCall_public entry loan same
  have bytes (v : ReceiveCompletion socket) (m : Mem) :=
    writeBytes_hidden (h := hidden owner) (m := m) (receiveCall s).payload v.payloadPatches
      (fun x mem => decide_eq_true (payload _ (v.payload_offsets x mem)))
  have data := (bytes c s.mem).trans ((congrArg Cpu.mem same).trans (bytes d t.mem).symm)
  have addr := writeBytes_public data (receiveCall s).sender (d.senderPatches.map fun (i,b) => (i.val,b))
  unfold receiveMemory
  rw [← pubCall, sender, length]
  cases d.senderLength with
  | none => exact addr
  | some n => exact eraseMemory_writeN _ _ _ addr _ _ 4

end Discv5.ShellReceive.X86_64.Windows
