import Proofs.Discv5ShellReceiveMacOSX86Delivery

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellReceive.X86_64.Linux (writeBytes writePartial)
open Discv5.Bucket.X86_64 (writeN_outside)
open Discv5.ShellReceive (ReceiveRequest Datagram packetCapacity)

def writeFrom (m : Mem) (p : Val) (bs : List UInt8) (k : Nat) : Mem :=
  (bs.zipIdx k).foldl (fun data (byte, i) => data.write (p + BitVec.ofNat 64 i) byte.toBitVec) m

theorem transfer_outside {p a : Val} (m : Mem) (bytes : List UInt8) (k : Nat)
    (apart : ∀ j, k ≤ j → j < k + bytes.length → a ≠ p + BitVec.ofNat 64 j) :
    (writeFrom m p bytes k).read a = m.read a := by
  induction bytes generalizing m k with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at apart
    change (writeFrom (m.write _ _) p bs (k+1)).read a = _
    rw [ih _ _ (fun j hj lt => apart j (by omega) (by omega)), Mem.read_write_ne]
    exact apart _ (by omega) (by omega)

theorem transfer_bytes (m : Mem) (p : Val) (bytes : List UInt8) (k i : Nat)
    (fit : i < bytes.length) (bound : k + bytes.length < 2^64) :
    (writeFrom m p bytes k).read (p + BitVec.ofNat 64 (k+i)) = bytes[i].toBitVec := by
  induction bytes generalizing m k i with
  | nil => cases fit
  | cons b bs ih =>
    simp only [List.length_cons] at bound fit
    change (writeFrom (m.write (p + BitVec.ofNat 64 k) b.toBitVec) p bs (k+1)).read _ = _
    cases i with
    | zero =>
      rw [transfer_outside]
      · exact Mem.read_write_same _ _ _
      intro j hj lt eq
      have same := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp eq)
      change (BitVec.ofNat 64 k).toNat = (BitVec.ofNat 64 j).toNat at same
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64),
        Nat.mod_eq_of_lt (by omega : j < 2^64)] at same
      omega
    | succ i =>
      rw [show k + (i+1) = k+1+i by omega]
      exact ih _ (k+1) i (by omega) (by omega)

theorem native_transfer_outside {req : ReceiveRequest} {u : Cpu} {a : Val}
    (reply : NativeReceive req) (packet : Datagram) (transferred : reply.reply = .transferred packet)
    (size : req.capacity = packetCapacity) (process : ProcessView) (free : BuffersApart u process a) :
    (reply.memory u).read a = u.mem.read a := by
  let data := packet.bytes.take req.capacity
  let payload := writeBytes u.mem u.regs.rsi data
  have frame : payload.read a = u.mem.read a := by
    apply transfer_outside u.mem data 0
    intro j _ hj
    simp only [data, List.length_take, Nat.zero_add, size] at hj
    exact free.payload j (by omega)
  let sender := writePartial payload u.regs.r8 reply.senderBytes
  have preserved : sender.read a = u.mem.read a :=
    (partial_outside payload reply.senderBytes free.sender).trans frame
  simp only [NativeReceive.memory, transferred]
  cases reply.returnedLength with
  | none => exact preserved
  | some len => exact (writeN_outside sender _ _ (len.toBitVec.zeroExtend 64) 4 free.length).trans preserved

theorem receive_transfer_stable {s u : Cpu} {req : ReceiveRequest} {exports : String → Val}
    {process : ProcessView} (loans : ReceiveLoans s u process exports)
    (live : u.ms = none) (pc : u.rip = s.rip + 783)
    (reply : NativeReceive req) (packet : Datagram) (transferred : reply.reply = .transferred packet)
    (size : req.capacity = packetCapacity) :
    Stable s exports (reply.memory (atReceive exports u)) := by
  obtain ⟨mem, rsi, r8, r9, _⟩ := receive_api_state (exports := exports) live pc loans.target
  apply loans.stable.preserved loans.buffers
  intro a free
  have grant : BuffersApart (atReceive exports u) process a :=
    ⟨by rw [rsi]; exact free.payload, by rw [r8]; exact free.sender,
      by rw [r9]; exact free.length, free.errno⟩
  rw [native_transfer_outside reply packet transferred size process grant, mem]
  exact free.link.read _ _

end Discv5.ShellReceive.MacOS.X86_64
