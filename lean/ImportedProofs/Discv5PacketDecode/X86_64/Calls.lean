import ImportedProofs.Discv5PacketDecode.X86_64.Layout

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

inductive Callee
  | copyMasked | ctr | copyNonce | copyIv | copyAssociated | copyMessageId | copyIdNonce
  | loadSequence | copyHandshakeId | copySignature | copyKey | copyRecord

def Callee.site : Callee → Nat
  | .copyMasked => 163
  | .ctr => 187
  | .copyNonce => 286
  | .copyIv => 408
  | .copyAssociated => 431
  | .copyMessageId => 516
  | .copyIdNonce => 555
  | .loadSequence => 569
  | .copyHandshakeId => 658
  | .copySignature => 677
  | .copyKey => 699
  | .copyRecord => 727

def Callee.target (p : Program) : Callee → Val
  | .ctr => p.ctr
  | .loadSequence => p.loadBE
  | _ => p.copy

def Callee.pc (p : Program) (c : Callee) : Val :=
  p.wrapper + BitVec.ofNat 64 c.site

def Callee.resume (p : Program) (c : Callee) : Val := p.wrapper + BitVec.ofNat 64 (c.site + 5)

def Callee.op (p : Program) (c : Callee) : Instr :=
  ⟨.call (.rel (c.target p - c.resume p)), 5⟩

theorem Callee.linked {p : Program} (c : Callee)
    (reloc : Relocations p.wrapper p.copy p.ctr p.loadBE p.calls) :
    decode (decodedBytes p.calls c.site) c.site = some (c.op p) := by
  have member : c.site ∈ calls := by cases c <;> decide
  simp only [decodedBytes, if_pos member]
  cases c
  · exact reloc.copyMasked
  · exact reloc.ctr
  · exact reloc.copyNonce
  · exact reloc.copyIv
  · exact reloc.copyAssociated
  · exact reloc.copyMessageId
  · exact reloc.copyIdNonce
  · exact reloc.loadSequence
  · exact reloc.copyHandshakeId
  · exact reloc.copySignature
  · exact reloc.copyKey
  · exact reloc.copyRecord

def CallState (s : Cpu) (target : Val) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)
    rip := target}

theorem Callee.retired {p : Program} {authority : Authority} (c : Callee) (s : Cpu)
    (live : s.ms = none) (atCall : s.rip = c.pc p) (code : ImageLoaded p.wrapper p.calls s.mem)
    (reloc : Relocations p.wrapper p.copy p.ctr p.loadBE p.calls)
    (legal : canonical (c.target p) = true)
    (grants : PermittedAccesses authority s (c.op p) [⟨true, s.regs.get .rsp - 8#64, 8⟩]) :
    let child := CallState s (c.target p)
    let event : Event := (s.rip, c.op p, [⟨true, s.regs.get .rsp - 8#64, 8⟩])
    Replay p.wrapper p.calls authority s [event] child := by
  have site : c.site ∈ offsets := by cases c <;> decide
  have fit : c.site + (c.op p).len ≤ extent := by
    change c.site + 5 ≤ extent
    cases c <;> decide
  have loaded := fetch_loaded atCall site (c.linked reloc) fit code
  have resume : s.rip + 5#64 = c.resume p := by
    rw [atCall, Callee.pc, Callee.resume, BitVec.add_assoc, BitVec.ofNat_add]
  have target : s.rip + 5#64 + (c.target p - c.resume p) = c.target p := by
    rw [resume, BitVec.add_comm, BitVec.sub_add_cancel]
  have transition : step (c.op p) s = CallState s (c.target p) := by
    rw [Callee.op, step_call_rel _ live (target.symm ▸ legal)]
    simp only [target]
    rfl
  exact .step live loaded (.branchLink _ rfl) rfl grants (transition.symm ▸ .nil _)

end Discv5.PacketDecode.X86_64
