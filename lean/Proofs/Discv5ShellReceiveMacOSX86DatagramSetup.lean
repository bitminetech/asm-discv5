import Proofs.Discv5ShellReceiveMacOSX86DatagramRun

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.Bucket.X86_64 (writeN_outside read_word_unchanged)
open Discv5.ShellReceive (packetCapacity senderCapacity)

structure DatagramApart (u : Cpu) (process : ProcessView) (a : Val) : Prop where
  payload : ApartBytes (u.regs.r12 + 56) a packetCapacity
  sender : ApartBytes (u.regs.rsp + 16) a senderCapacity
  length : ApartBytes (u.regs.rsp + 144) a 4
  errno : ApartBytes process.errnoAddress a 4
  link : WordApart (u.regs.rsp - 8) a

structure DatagramLoans (s u : Cpu) (process : ProcessView) (exports : String → Val) : Prop where
  stable : Stable s exports u.mem
  sp : u.regs.rsp = s.regs.rsp - 264
  code : TextApart s.rip u.regs.r12
  stack : StackApart s u.regs.r12
  outside : ReturnOutside s
  valid : canonical (continuation s) = true
  target : canonical (rebaseAddress s.rip receiveImport.trampoline) = true
  errnoTarget : canonical (rebaseAddress s.rip errnoImport.trampoline) = true
  landing : canonical (s.rip + 866) = true
  imports : ImportDisjoint s.rip (u.regs.rsp - 8)
  link : LinkApart s (u.regs.rsp - 8) process.errnoAddress
  buffers : Excludes s (DatagramApart u process)
  socket : ∀ i < 8, ApartBytes (u.regs.rsp + 144) (u.regs.rbx + BitVec.ofNat 64 i) 4

def receiveFD (u : Cpu) : UInt32 :=
  UInt32.ofBitVec ((u.mem.readSize .q u.regs.rbx).truncate 32)

theorem receive_setup {s u : Cpu} {process : ProcessView} {exports : String → Val}
    (loans : DatagramLoans s u process exports) (live : u.ms = none) (pc : u.rip = s.rip + 741) :
    let v := datagramCall u
    ∃ trace, Segment s.rip (continuation s) u trace v ∧ trace.length = 7 ∧
      v.rip = s.rip + 783 ∧ v.ms = none ∧ v.regs.rsp = u.regs.rsp ∧ v.regs.r12 = u.regs.r12 ∧
      v.flags.df = u.flags.df ∧ ReceiveLoans s v process exports ∧
      request .receive v = .datagram (receiveFD u) (u.regs.r12 + 56) packetCapacity 128
        (u.regs.rsp + 16) (u.regs.rsp + 144) ∧ v.mem.readSize .d v.regs.r9 = 128 := by
  let v := datagramCall u
  have frame (a : Val) (h : ApartBytes (u.regs.rsp + 144) a 4) :
      (datagramLength u).read a = u.mem.read a := writeN_outside _ _ _ 128 _ h
  have stable : Stable s exports (datagramLength u) :=
    loans.stable.preserved loans.buffers (fun a h => frame a h.length)
  have fd : (datagramLength u).readSize .q u.regs.rbx = u.mem.readSize .q u.regs.rbx :=
    read_word_unchanged _ fun i h => frame _ (loans.socket i h)
  obtain ⟨trace, len, run⟩ := (datagram_block live pc loans.stable.image stable.image).run loans.outside
  obtain ⟨next, mem, active, socket, payload, cap, flags, sender, size, sp, event, df⟩ := receive_arguments u live
  change (datagramCall u).regs.rsp = _ at sp
  change (datagramCall u).regs.r12 = _ at event
  have safe (a : Val) (h : DatagramApart u process a) : ReceiveApart v process a :=
    ⟨⟨by rw [show v.regs.rsi = _ from payload]; exact h.payload,
       by rw [show v.regs.r8 = _ from sender]; exact h.sender,
       by rw [show v.regs.r9 = _ from size]; exact h.length, h.errno⟩,
       by rw [show v.regs.rsp = _ from sp]; exact h.link⟩
  refine ⟨trace, run, len, next.trans ?_, active, sp, event, df, ?_, ?_, ?_⟩
  · rw [pc, BitVec.add_assoc]; rfl
  · refine ⟨?_, sp.trans loans.sp, ?_, ?_, loans.outside, loans.valid, loans.target,
      loans.errnoTarget, loans.landing, ?_, ?_, ?_⟩
    · rw [show (datagramCall u).mem = _ from mem]; exact stable
    · rw [event]; exact loans.code
    · rw [event]; exact loans.stack
    · rw [sp]; exact loans.imports
    · rw [sp]; exact loans.link
    · exact ⟨fun i h => safe _ (loans.buffers.text i h),
        fun k hk i h => safe _ (loans.buffers.registers k hk i h),
        fun i hi n h => safe _ (loans.buffers.stub i hi n h),
        fun i hi n h => safe _ (loans.buffers.slot i hi n h),
        fun i hi => safe _ (loans.buffers.endpoint i hi)⟩
  · change (datagramCall u).regs.rdi = (datagramLength u).readSize .q u.regs.rbx at socket
    unfold request
    dsimp only
    rw [socket, fd]
    simp only [datagramCall, payload, cap, flags, sender, size, receiveFD]
    rfl
  · rw [show (datagramCall u).mem = _ from mem, show (datagramCall u).regs.r9 = _ from size]
    exact read_errno u.mem ⟨0, u.regs.rsp + 144⟩ 128

end Discv5.ShellReceive.MacOS.X86_64
