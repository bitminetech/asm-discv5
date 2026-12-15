import Proofs.Discv5ShellReceiveMacOSX86TransferReadback

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellEndpoint.X86_64 (Entry Completed EventGranted Frame readEndpoint)
open Discv5.ShellEndpoint (reference)
open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Zero.X86_64 (Grants)

open Discv5.ShellReceive (received senderCapacity eventCapacity)
open Discv5.ShellReceive.X86_64.Linux (EventImage idle_header_image)
open Discv5.Bucket.X86_64 (read_word_unchanged writeN_outside readN_bit)

theorem sender_length_saved (m : Mem) (sp link : Val) :
    (m.writeSize .q (sp - 8) link).readSize .d (sp + 144) = m.readSize .d (sp + 144) := by
  have saved (i : Nat) (hi : i < 4) :
      (m.writeSize .q (sp - 8) link).read (sp + 144 + BitVec.ofNat 64 i) =
        m.read (sp + 144 + BitVec.ofNat 64 i) := by
    apply writeN_outside m _ _ link 8
    intro j hj eq
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.add_assoc] at eq
    have clash := congrArg BitVec.toNat ((BitVec.add_right_inj sp).mp eq)
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at clash
    change (144 + i % 2^64) % 2^64 = (18446744073709551608 + j % 2^64) % 2^64 at clash
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((m.writeSize .q (sp - 8) link).readN (sp + 144) 4).getLsbD i =
    (m.readN (sp + 144) 4).getLsbD i
  by_cases small : i < 32
  · have split : 8 * (i / 8) + i % 8 = i := by omega
    conv => lhs; arg 2; rw [← split]
    conv => rhs; arg 2; rw [← split]
    rw [readN_bit _ _ 4 _ _ (by omega) (by omega) (by omega),
      readN_bit _ _ 4 _ _ (by omega) (by omega) (by omega), saved _ (by omega)]
  · rw [Discv5.ShellEndpoint.X86_64.readN_high _ _ _ _ (by omega),
      Discv5.ShellEndpoint.X86_64.readN_high _ _ _ _ (by omega)]

structure DatagramEntry (s u : Cpu) (process : ProcessView) (exports : String → Val)
    (req : ReceiveRequest) : Prop where
  loans : DatagramLoans s u process exports
  pc : u.rip = s.rip + 741
  live : u.ms = none
  event : u.regs.r12 = s.regs.rdx
  fd : receiveFD u = req.socket.descriptor.toUInt32
  size : req.capacity = packetCapacity
  addressSize : req.addressCapacity = senderCapacity

def ReceiveArguments (s u api : Cpu) (req : ReceiveRequest) : Prop :=
  request .receive api = .datagram req.socket.descriptor.toUInt32 (s.regs.rdx + 56)
    req.capacity 128 (u.regs.rsp + 16) (u.regs.rsp + 144) ∧
  api.mem.readSize .d (u.regs.rsp + 144) = BitVec.ofNat 64 req.addressCapacity

variable {s u : Cpu} {exports : String → Val} {process : ProcessView} {req : ReceiveRequest}

theorem receive_arguments_at_entry (e : DatagramEntry s u process exports req) :
    let v := datagramCall u
    ∃ trace, Segment s.rip (continuation s) u trace v ∧ trace.length = 7 ∧
      v.rip = s.rip + 783 ∧ v.ms = none ∧ v.regs.rsp = u.regs.rsp ∧ v.regs.r12 = s.regs.rdx ∧
      v.flags.df = u.flags.df ∧ ReceiveLoans s v process exports ∧
      ReceiveArguments s u (atReceive exports v) req ∧ v.regs.rsi = v.regs.r12 + 56 ∧
      v.regs.r8 = v.regs.rsp + 16 ∧ v.regs.r9 = v.regs.rsp + 144 := by
  obtain ⟨trace, run, n, pc, live, stack, event, df, loans, args, len⟩ :=
    receive_setup e.loans e.live e.pc
  obtain ⟨_, _, _, _, data, _, _, source, ptr, _⟩ := receive_arguments u e.live
  obtain ⟨mem, _⟩ := receive_api_state (exports := exports) live pc loans.target
  refine ⟨trace, run, n, pc, live, stack, event.trans e.event, df, loans, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [receive_request_at_export exports _ pc live loans.target, args, e.event, e.fd, e.size]
  · rw [mem, stack, sender_length_saved, ← show (datagramCall u).regs.r9 = _ from ptr, len, e.addressSize]
    rfl
  · rw [event]; exact data
  · rw [stack]; exact source
  · rw [stack]; exact ptr

end Discv5.ShellReceive.MacOS.X86_64
