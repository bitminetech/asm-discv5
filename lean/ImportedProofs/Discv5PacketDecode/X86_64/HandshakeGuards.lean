import ImportedProofs.Discv5PacketDecode.X86_64.AuthChallenge

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open EthLibPacket.Networking.Discv5 (NodeId)

def rejectWhen (cc : Cc) (skip : Val) (width : Nat) : Instr := ⟨.jcc cc skip, width⟩

def handshakeTestEvents (p : Program) (site : Nat) (cmp : Instr) (cc : Cc) (skip : Val) (width : Nat)
    (accesses : List Crypto.ARM64.Imported.DataAccess) : List Event :=
  [(p.wrapper + BitVec.ofNat 64 site, cmp, accesses),
   (p.wrapper + BitVec.ofNat 64 (site + cmp.len), rejectWhen cc skip width, [])]

theorem Entry.handshake_guard_at {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (cmp : Instr) (cc : Cc) (skip : Val) (width site : Nat) (rejects : Bool)
    (images : Images p s) (first : ReadyStep p initial packet.size site cmp s)
    (second : ReadyStep p initial packet.size (site + cmp.len) (rejectWhen cc skip width) (step cmp s))
    (edge : BitVec.ofNat 64 (site + cmp.len + width) + skip = 736#64)
    (test : cc.eval (step cmp s).flags = rejects)
    (unchanged : (step cmp s).mem = s.mem ∧ (step cmp s).regs = s.regs) :
    ∃ trace out, Replay p.wrapper p.calls a s trace out ∧
      trace = handshakeTestEvents p site cmp cc skip width ((localAccesses s cmp).getD []) ∧
      out.rip = (if rejects then p.wrapper + 736#64 else p.wrapper + BitVec.ofNat 64 (site + cmp.len + width)) ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  let checked := step cmp s
  let jump := rejectWhen cc skip width
  have path : ReadyPath p initial packet.size [(site, cmp), (site + cmp.len, jump)] s :=
    ⟨first, second, trivial⟩
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  have fallthrough : checked.rip + BitVec.ofNat 64 width =
      p.wrapper + BitVec.ofNat 64 (site + cmp.len + width) := by
    rw [show checked.rip = _ from second.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have target : checked.rip + BitVec.ofNat 64 width + skip = p.wrapper + 736#64 := by
    rw [fallthrough, BitVec.add_assoc, edge]
  have valid := (entry.code_at (offset := 736) (by decide)).1
  have action := step_jcc (s := checked) (len := width) cc skip second.live (fun _ => by rw [target]; exact valid)
  have exactTrace : trace = handshakeTestEvents p site cmp cc skip width ((localAccesses s cmp).getD []) := by
    have nextPC : checked.rip = p.wrapper + BitVec.ofNat 64 (site + cmp.len) := second.pc
    have seen : localAccesses checked jump = some [] := rfl
    rw [ran.events_eq]
    change [(s.rip, cmp, (localAccesses s cmp).getD []), (checked.rip, jump, (localAccesses checked jump).getD [])] = _
    rw [first.pc, nextPC, seen]
    rfl
  refine ⟨trace, step jump checked, ran.replay, exactTrace, ?_⟩
  change step ⟨.jcc cc skip, width⟩ checked = _ at action
  rw [show jump = ⟨.jcc cc skip, width⟩ from rfl, action, show cc.eval checked.flags = rejects from test,
    target, fallthrough]
  exact ⟨rfl, unchanged.1, unchanged.2, second.live⟩

def checkHandshakeLength : Instr := compareWord (.reg .rcx) (.imm 131) 7
def checkRecordLength : Instr := compareWord (.reg .rcx) (.imm 300) 7

set_option maxRecDepth 12000 in
theorem Entry.handshake_minimum {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 594#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace out, Replay p.wrapper p.calls a s trace out ∧
      trace = handshakeTestEvents p 594 checkHandshakeLength .b 129 6 [] ∧
      out.rip = (if (s.regs.get .rcx).toNat < 131 then p.wrapper + 736#64 else p.wrapper + 607#64) ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  have effect : step checkHandshakeLength s = _ := cmp_immediate_state s live .rcx 131 7
  obtain ⟨trace, out, ran, exactTrace, target, after⟩ := entry.handshake_guard_at checkHandshakeLength .b 129 6 594
    (decide ((s.regs.get .rcx).toNat < 131)) images
    (.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl)
    (.empty (by rw [effect, pc, BitVec.add_assoc]; rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [effect]; exact live) rfl)
    (by decide) (by rw [effect]; exact below_decision _ _ _) (by rw [effect]; exact ⟨rfl, rfl⟩)
  exact ⟨trace, out, ran, exactTrace, by simpa only [decide_eq_true_eq] using target, after⟩

set_option maxRecDepth 12000 in
theorem Entry.handshake_maximum {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 628#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace out, Replay p.wrapper p.calls a s trace out ∧
      trace = handshakeTestEvents p 628 checkRecordLength .a 99 2 [] ∧
      out.rip = (if 300 < (s.regs.get .rcx).toNat then p.wrapper + 736#64 else p.wrapper + 637#64) ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  have effect : step checkRecordLength s = _ := cmp_immediate_state s live .rcx 300 7
  obtain ⟨trace, out, ran, exactTrace, target, after⟩ := entry.handshake_guard_at checkRecordLength .a 99 2 628
    (decide (300 < (s.regs.get .rcx).toNat)) images
    (.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl)
    (.empty (by rw [effect, pc, BitVec.add_assoc]; rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by rw [effect]; exact live) rfl)
    (by decide) (by rw [effect]; exact above64 _ _ _) (by rw [effect]; exact ⟨rfl, rfl⟩)
  exact ⟨trace, out, ran, exactTrace, by simpa only [decide_eq_true_eq] using target, after⟩

def compareAuthOctet (field : Nat) (octet : BitVec 8) : Instr :=
  ⟨.bin .cmp .b (.mem (adr .r15 (BitVec.ofNat 64 field))) (.imm (octet.zeroExtend 64)), 5⟩

theorem step_compare_auth_octet (s : Cpu) (live : s.ms = none) (field : Nat) (octet : BitVec 8) :
    step (compareAuthOctet field octet) s = {s with
      flags := Flags.sub .b (s.mem.readSize .b (s.regs.get .r15 + BitVec.ofNat 64 field))
        (octet.zeroExtend 64) s.flags
      rip := s.rip + 5#64} := by
  have truncated : Value.trunc .b (octet.zeroExtend 64) = octet.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have bound := BitVec.isLt octet
    change octet.toNat &&& 255 = octet.toNat
    rw [show 255 = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bound]
  simp [compareAuthOctet, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Operand.locked,
    adr, Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, truncated]

theorem octet_decision (m : Mem) (ptr : Val) (octet : BitVec 8) (f : Flags) :
    Cc.ne.eval (Flags.sub .b (m.readSize .b ptr) (octet.zeroExtend 64) f) =
      decide (m.read ptr ≠ octet) := by
  have read : m.readSize .b ptr = (m.read ptr).zeroExtend 64 := by
    unfold Mem.readSize
    change ((0#64 <<< 8) ||| (m.read ptr).zeroExtend 64) = _
    simp
  have trunc (x : BitVec 8) : Value.trunc .b (x.zeroExtend 64) = x.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have bound := BitVec.isLt x
    change x.toNat &&& 255 = x.toNat
    rw [show 255 = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bound]
  rw [read, compare_rejects, trunc, trunc]
  congr 1
  apply propext
  constructor
  · intro different same
    exact different (congrArg (BitVec.zeroExtend 64) same)
  · intro different same
    apply different
    have narrowed := congrArg (fun v : BitVec 64 => v.setWidth 8) same
    change ((m.read ptr).setWidth 64).setWidth 8 = (octet.setWidth 64).setWidth 8 at narrowed
    simpa [BitVec.setWidth_setWidth_of_le] using narrowed

set_option maxRecDepth 12000 in
theorem Entry.check_auth_octet {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {site : Nat} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + BitVec.ofNat 64 site) (ready : FixedAuthReady p initial s packet)
    (field : Nat) (octet : BitVec 8) (skip : Val)
    (cmpSite : site ∈ offsets) (cmpLocal : site ∉ calls) (cmpFit : site + 5 ≤ extent)
    (cmpDecoded : decode archiveTemplate site = some (compareAuthOctet field octet))
    (jumpSite : site + 5 ∈ offsets) (jumpLocal : site + 5 ∉ calls) (jumpFit : site + 5 + 2 ≤ extent)
    (jumpDecoded : decode archiveTemplate (site + 5) = some (rejectWhen .ne skip 2))
    (edge : BitVec.ofNat 64 (site + 5 + 2) + skip = 736#64) (fieldFit : 23 + field + 1 ≤ 496) :
    ∃ trace out, Replay p.wrapper p.calls a s trace out ∧
      trace = handshakeTestEvents p site (compareAuthOctet field octet) .ne skip 2
        [⟨false, plaintextBase initial + BitVec.ofNat 64 (23 + field), 1⟩] ∧
      out.rip = (if s.mem.read (plaintextBase initial + BitVec.ofNat 64 (23 + field)) ≠ octet
        then p.wrapper + 736#64 else p.wrapper + BitVec.ofNat 64 (site + 5 + 2)) ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  have effect := step_compare_auth_octet s ready.live field octet
  have address : s.regs.get .r15 + BitVec.ofNat 64 field =
      plaintextBase initial + BitVec.ofNat 64 (23 + field) := by
    rw [ready.auth, BitVec.ofNat_add, BitVec.add_assoc]
  have access : localAccesses s (compareAuthOctet field octet) =
      some [⟨false, s.regs.get .r15 + BitVec.ofNat 64 field, 1⟩] := by
    simp [localAccesses, compareAuthOctet, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes]
  have first : ReadyStep p initial packet.size site (compareAuthOctet field octet) s :=
    ⟨pc, cmpSite, cmpLocal, cmpFit, cmpDecoded, ready.live,
      one_read access (fun x h => entry.plaintext_read fieldFit (address ▸ h))⟩
  have second : ReadyStep p initial packet.size (site + 5) (rejectWhen .ne skip 2)
      (step (compareAuthOctet field octet) s) :=
    .empty (by rw [effect, pc, BitVec.ofNat_add, BitVec.add_assoc])
      jumpSite jumpLocal jumpFit jumpDecoded (by rw [effect]; exact ready.live) rfl
  obtain ⟨trace, out, ran, exactTrace, result, other⟩ :=
    entry.handshake_guard_at (compareAuthOctet field octet) .ne skip 2 site
      (decide (s.mem.read (plaintextBase initial + BitVec.ofNat 64 (23 + field)) ≠ octet))
      ready.images first second edge
      (by rw [effect, ← address]; exact octet_decision _ _ _ _)
      (by rw [effect]; exact ⟨rfl, rfl⟩)
  exact ⟨trace, out, ran, by rw [exactTrace, access, address]; rfl, by simpa only [decide_eq_true_eq] using result, other⟩

set_option maxRecDepth 12000 in
theorem Entry.handshake_signature_width {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 607#64) (ready : FixedAuthReady p initial s packet) :
    ∃ trace out, Replay p.wrapper p.calls a s trace out ∧
      trace = handshakeTestEvents p 607 (compareAuthOctet 32 64) .ne 122 2
        [⟨false, plaintextBase initial + 55#64, 1⟩] ∧
      out.rip = (if s.mem.read (plaintextBase initial + 55#64) ≠ 64#8
        then p.wrapper + 736#64 else p.wrapper + 614#64) ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  obtain ⟨trace, out, ran, exactTrace, target, after⟩ := entry.check_auth_octet pc ready 32 64 122
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
  exact ⟨trace, out, ran, exactTrace, target, after⟩

set_option maxRecDepth 12000 in
theorem Entry.handshake_key_width {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 614#64) (ready : FixedAuthReady p initial s packet) :
    ∃ trace out, Replay p.wrapper p.calls a s trace out ∧
      trace = handshakeTestEvents p 614 (compareAuthOctet 33 33) .ne 115 2
        [⟨false, plaintextBase initial + 56#64, 1⟩] ∧
      out.rip = (if s.mem.read (plaintextBase initial + 56#64) ≠ 33#8
        then p.wrapper + 736#64 else p.wrapper + 621#64) ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  obtain ⟨trace, out, ran, exactTrace, target, after⟩ := entry.check_auth_octet pc ready 33 33 115
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
  exact ⟨trace, out, ran, exactTrace, target, after⟩

end Discv5.PacketDecode.X86_64
