import ImportedProofs.Discv5SendWhoareyouX86_64.ScalarNative
import Equal.Discv5SendPacketX86_64
import Proofs.AES128CTR.X86WrapperBaseline

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.AES128CTR.X86_64

def CallEvent (call : Callee) (base copy ctr send : Val) (s : Cpu) : Event :=
  (s.rip, call.instruction base copy ctr send, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

structure CallEntry (call : Callee) (base copy ctr send : Val) (edges : CallWords) (s : Cpu) : Prop where
  live : s.ms = none
  position : s.rip = base + BitVec.ofNat 64 call.site
  canonicalTarget : canonical (call.destination copy ctr send) = true
  relocation : Relocations base copy ctr send edges
  resident : ExactLoaded base edges s.mem

theorem CallEntry.retire {call : Callee} {base copy ctr send : Val} {edges : CallWords}
    {s : Cpu} (entry : CallEntry call base copy ctr send edges s) :
    Retires base edges s [CallEvent call base copy ctr send s] (called s (call.destination copy ctr send)) :=
  call.retired entry.live entry.position entry.canonicalTarget entry.relocation
    (entry.resident.instruction_bytes entry.relocation)

theorem CallEntry.continuation {call : Callee} {base copy ctr send : Val} {edges : CallWords}
    {s : Cpu} (entry : CallEntry call base copy ctr send edges s) :
    let child := called s (call.destination copy ctr send)
    child.mem.readSize .q (child.regs.get .rsp) = call.resume base := by
  dsimp only
  rw [called_return, entry.position, BitVec.add_assoc, Callee.resume]
  cases call <;> rfl

theorem copy_child {branch : Callee} {base copy ctr send : Val} {edges : CallWords} {s : Cpu}
    {grants : Discv5.Copy.X86_64.Grants}
    (call : CallEntry branch base copy ctr send edges s)
    (target : branch.destination copy ctr send = copy)
    (ready : Discv5.Copy.X86_64.Entry grants (called s copy)) :
    ∃ out events,
      Retires base edges s [CallEvent branch base copy ctr send s] (called s copy) ∧
      Discv5.Copy.X86_64.Completed (called s copy) out events ∧
      out.ms = none ∧ out.rip = branch.resume base ∧
      out.regs.rsp = s.regs.rsp ∧ Discv5.Copy.X86_64.kept out = Discv5.Copy.X86_64.kept (called s copy) ∧
      events.length = (called s copy).regs.rdx.toNat + 4 ∧
      (Discv5.Copy.X86_64.readBytes out.mem (called s copy).regs.rdi (called s copy).regs.rdx.toNat =
          Discv5.Copy.reference
            (Discv5.Copy.X86_64.readBytes (called s copy).mem (called s copy).regs.rsi (called s copy).regs.rdx.toNat) ∧
        out.regs.rax = (called s copy).regs.rdi + (called s copy).regs.rdx) ∧
      (∀ event ∈ events, Discv5.Copy.X86_64.Granted grants (called s copy) event) ∧
      ∀ p, ¬(Discv5.Copy.X86_64.destination (called s copy)).Contains p →
        out.mem.read p = (called s copy).mem.read p := by
  let verified := X86_64.discv5_copy.equal
  obtain ⟨⟨out, events, completed, live, bound⟩, _⟩ := verified.termination _ _ ready
  obtain ⟨kept, stack, link⟩ := verified.abi _ _ _ _ ready completed
  have returns : Discv5.Copy.X86_64.continuation (called s copy) = branch.resume base := by
    rw [← target]
    exact call.continuation
  have initialSP : (called s copy).regs.rsp + 8 = s.regs.rsp := by
    change ((called s copy).regs.get .rsp) + 8 = s.regs.get .rsp
    simp [called, BitVec.sub_add_cancel]
  have step := call.retire
  rw [congrArg (called s) target] at step
  exact ⟨out, events, step, completed, live, link.trans returns, stack.trans initialSP, kept,
    bound, verified.reference _ _ _ _ ready completed, verified.memorySafety _ _ _ _ ready completed⟩

theorem ctr_child {base copy ctr send cryptoBase : Val} {edges : CallWords} {s : Cpu}
    (call : CallEntry .ctr base copy ctr send edges s)
    (child : WrapperInvocation cryptoBase) (entry : child.cpu = called s ctr)
    (env : child.Environment) :
    ∃ out events,
      Retires base edges s [CallEvent .ctr base copy ctr send s] child.cpu ∧
      CtrScheduledRun cryptoBase child.authority env 0 child.cpu events out ∧
      events.length ≤ child.bound ∧ WrapperResult child out ∧
      out.rip = Callee.ctr.resume base ∧ out.regs.rsp = s.regs.rsp ∧
      ∀ event ∈ events, CallAccess child.scope (ReportedAccess event.1 event.2.1 event.2.2) := by
  have complete : Crypto.HMACSHA256.BorrowedNative.Complete wrapperSpecification :=
    aes128_ctr.equal.referenceAndSafety
  obtain ⟨out, events, run, bound, result, access⟩ := complete child env
  have link : child.cpu.mem.readSize .q (child.cpu.regs.get .rsp) = Callee.ctr.resume base := by
    rw [entry]
    exact call.continuation
  have stack : child.cpu.regs.get .rsp + 8#64 = s.regs.get .rsp := by
    rw [entry]
    simp [called, BitVec.sub_add_cancel]
  exact ⟨out, events, entry.symm ▸ call.retire, run, bound, result, result.returns.trans link,
    result.stack.trans stack, fun event present => access _ present _ (List.mem_singleton_self _)⟩

theorem send_child {base copy ctr send : Val} {edges : CallWords} {s : Cpu}
    {grants : Discv5.SendPacket.X86_64.Grants} {actual : Nat}
    {destination : Discv5.SendPacket.Destination} {padding : Fin 32 → UInt8} {packet : ByteArray}
    (call : CallEntry .sendPacket base copy ctr send edges s)
    (ready : Discv5.SendPacket.X86_64.Entry grants actual (called s send))
    (inputs : Discv5.SendPacket.X86_64.Inputs (called s send) destination padding packet) :
    ∃ out events,
      Retires base edges s [CallEvent .sendPacket base copy ctr send s] (called s send) ∧
      Discv5.SendPacket.X86_64.Completed (called s send) out events ∧ events.length ≤ 2740 ∧
      Discv5.SendPacket.X86_64.Result (called s send) out destination padding packet ∧
      out.ms = none ∧ out.rip = Callee.sendPacket.resume base ∧ out.regs.rsp = s.regs.rsp ∧
      ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] →
        out.regs.get r = s.regs.get r := by
  let verified := X86_64.discv5_send_packet.equal
  obtain ⟨out, events, completed, bound, _⟩ := verified.termination _ _ _ ready
  obtain ⟨live, returnPC, stack, saved⟩ := verified.abi _ _ _ _ _ ready completed
  have link : Discv5.SendPacket.X86_64.continuation (called s send) = Callee.sendPacket.resume base :=
    call.continuation
  have initialSP : (called s send).regs.rsp + 8 = s.regs.rsp := by
    change ((called s send).regs.get .rsp) + 8 = s.regs.get .rsp
    simp [called, BitVec.sub_add_cancel]
  refine ⟨out, events, call.retire, completed, bound, verified.reference _ _ _ _ _ _ _ _ ready inputs completed,
    live, returnPC.trans link, stack.trans initialSP, ?_⟩
  intro r member
  have other : r ≠ .rsp := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact (saved r member).trans (Regs.get_set_ne _ _ _ _ (Ne.symm other))

end Discv5.SendWhoareyou.X86_64
