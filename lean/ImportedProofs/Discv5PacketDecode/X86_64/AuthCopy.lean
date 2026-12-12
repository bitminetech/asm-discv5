import ImportedProofs.Discv5PacketDecode.X86_64.AuthCopyArgs

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open EthLibPacket.Networking.Discv5 (NodeId)

def authCopyEvents (p : Program) (initial : Cpu) (dst src n : Nat) :
    List Discv5.Copy.X86_64.Observation :=
  Discv5.Copy.X86_64.callTrace p.copy (initial.regs.rdx + BitVec.ofNat 64 dst)
    (plaintextBase initial + BitVec.ofNat 64 (23 + src)) (privateStack initial - 8#64) n

theorem Entry.fixed_auth_copy {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (c : Callee) (target : c.target p = p.copy)
    {dst dw src sw n : Nat} (width : src = 0 → sw = 3)
    (callPC : s.rip + (BitVec.ofNat 64 dw + BitVec.ofNat 64 sw + 5#64) = c.pc p)
    (live : s.ms = none) (forward : s.flags.df = false) (images : Images p s)
    (stack : s.regs.get .rsp = privateStack initial)
    (header : s.regs.get .r12 = initial.regs.rdx) (auth : s.regs.get .r15 = plaintextBase initial + 23#64)
    (sourceFits : 23 + src + n ≤ 496) (destinationFits : dst + n ≤ 1064)
    {bytes : List UInt8} (length : bytes.length = n)
    (sourceBytes : Bytes s.mem (plaintextBase initial + BitVec.ofNat 64 (23 + src)) bytes)
    {trace : List Event}
    (setup : Replay p.wrapper p.calls a s trace (runLinear (authCopyArgs dst dw src sw (BitVec.ofNat 64 n)) s)) :
    ∃ (before out : Cpu) (events : List Discv5.Copy.X86_64.Observation) (callTrace : List Event),
      Replay p.wrapper p.calls a s callTrace (CallState before p.copy) ∧
      CopyLoan p initial (CallState before p.copy) packet.size ∧
      Discv5.Copy.X86_64.Completed (CallState before p.copy) out events ∧ events.length = n + 4 ∧
      HeaderCopyResult p initial before out c dst bytes ∧ before.mem = s.mem ∧
      out.regs.get .r12 = initial.regs.rdx ∧ out.regs.get .r15 = plaintextBase initial + 23#64 ∧
      out.flags.df = false ∧ callTrace = trace ++ [callEvent p c (privateStack initial)] ∧
      events = authCopyEvents p initial dst src n := by
  let before := runLinear (authCopyArgs dst dw src sw (BitVec.ofNat 64 n)) s
  obtain ⟨pc, running, mem, pointerDst, pointerSrc, size, sp, head, source⟩ :=
    auth_copy_state s live dst dw src sw (BitVec.ofNat 64 n) width
  have atCall : before.rip = c.pc p := pc.trans callPC
  have callerSP : before.regs.get .rsp = privateStack initial := sp.trans stack
  have direction := (congrArg (·.2.2.2.2.2) setup.platform).trans forward
  have beforeImages := entry.replay_images images setup
  have dstAddr : before.regs.rdi = initial.regs.rdx + BitVec.ofNat 64 dst := by
    change before.regs.get .rdi = _
    rw [pointerDst, header]
  have srcAddr : before.regs.rsi = plaintextBase initial + BitVec.ofNat 64 (23 + src) := by
    change before.regs.get .rsi = _
    rw [pointerSrc, auth, BitVec.ofNat_add, BitVec.add_assoc]
  have count : before.regs.rdx.toNat = bytes.length := by
    change (before.regs.get .rdx).toNat = bytes.length
    rw [size, length]
    have bound : n < 2 ^ 32 := by omega
    change (n % 2 ^ 64) &&& (2 ^ 32 - 1) = n
    rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt bound
  have readable : Bytes before.mem (plaintextBase initial + BitVec.ofNat 64 (23 + src)) bytes := mem.symm ▸ sourceBytes
  have srcFit : 23 + src + bytes.length ≤ 496 := length.symm ▸ sourceFits
  have dstFit : dst + bytes.length ≤ 1064 := length.symm ▸ destinationFits
  have loan := entry.plain_copy_loan c target atCall callerSP running direction beforeImages
    srcFit dstFit srcAddr dstAddr count
  obtain ⟨out, events, copied, steps, result⟩ := entry.plain_copy_data c target atCall callerSP running
    direction beforeImages srcFit dstFit srcAddr dstAddr count readable
  have entered := Callee.retired c before running atCall beforeImages.wrapper entry.relocations
    (entry.call_target c) (entry.call_grants c atCall callerSP)
  rw [target] at entered loan copied
  refine ⟨before, out, events, trace ++ _, setup.append entered, loan, copied, steps.trans (congrArg (· + 4) length),
    result, mem, (congrArg (fun t : Cpu => t.regs.get .r12) result.kept).trans (head.trans header),
    (congrArg (fun t : Cpu => t.regs.get .r15) result.kept).trans (source.trans auth),
    (congrArg (fun t : Cpu => t.flags.df) result.kept).trans direction, ?_, ?_⟩
  · rw [callEvent, atCall, callerSP]
  · rw [copy_events_of_completed (entry.copy_entry loan) copied, authCopyEvents]
    change Discv5.Copy.X86_64.callTrace p.copy before.regs.rdi before.regs.rsi
      (before.regs.rsp - 8#64) before.regs.rdx.toNat = _
    have rsp : before.regs.rsp = privateStack initial := callerSP
    rw [dstAddr, srcAddr, rsp, count, length]

end Discv5.PacketDecode.X86_64
