import ImportedProofs.Discv5MessageDecrypt.X86_64.GuardReplay
import ImportedProofs.Discv5MessageDecrypt.X86_64.TraceBase

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice_inside)

theorem Entry.shared_readonly {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s : Cpu}
    {packet header key capacity} (h : Entry base copy gcm wc wg a s packet header key capacity)
    {p : Val} (shared : (parentScope base copy gcm s packet capacity).shared p) : ¬a.writable p :=
  fun writable => h.exclusive p (h.scopeRights.write p writable) shared

theorem Entry.header_readonly {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s : Cpu}
    {packet header key capacity} (h : Entry base copy gcm wc wg a s packet header key capacity)
    {p : Val} (headerByte : (headerBuffer s).Contains p) : ¬a.writable p :=
  h.shared_readonly (Or.inl headerByte)

theorem Entry.packet_readonly {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s : Cpu}
    {packet header key capacity} (h : Entry base copy gcm wc wg a s packet header key capacity)
    {p : Val} (packetByte : (packetBuffer s packet).Contains p) : ¬a.writable p :=
  h.shared_readonly (Or.inr (Or.inr (Or.inl packetByte)))

theorem span_read64 {m n : Mem} {r : Region} {off : Nat}
    (fit : off + 8 ≤ r.bytes) (valid : r.Valid)
    (same : ∀ p, r.Contains p → m.read p = n.read p) :
    m.readSize .q (r.base + BitVec.ofNat 64 off) = n.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same _ (contains_at valid _ (by omega))

structure AfterPrologue (initial staged : Cpu) (base : Val) (packet : ByteList) (header : Header) : Prop where
  pc : staged.rip = base + 41#64
  stack : staged.regs.get .rsp = privateStack initial
  live : staged.ms = none
  direction : staged.flags.df = initial.flags.df
  mem : staged.mem = pushSaves initial
  headerArg : staged.regs.get .rbx = initial.regs.rdi
  keyArg : staged.regs.get .rbp = initial.regs.rsi
  packetArg : staged.regs.get .r12 = initial.regs.rdx
  messageArg : staged.regs.get .r13 = initial.regs.rcx
  headerCount : (staged.regs.get .r14).toNat = header.associated.size
  packetCount : (staged.regs.get .r15).toNat = packet.bytes.size

theorem replay_prologue {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s : Cpu}
    {packet header key capacity} (h : Entry base copy gcm wc wg a s packet header key capacity) :
    ∃ events, LinkedReplay (wrapperFamily base wc wg) a s events (executeLinear prologue s) ∧
      AfterPrologue s (executeLinear prologue s) base packet header ∧ events = linearTrace prologue s := by
  let out := executeLinear prologue s
  obtain ⟨events, path⟩ := prologue_path h
  have run := path.replay h.codeRights (wrapper_loaded h.nativeLoaded)
  obtain ⟨pc, live, direction, stack, mem, hdr, key, pkt, msg, aad, count⟩ := prologue_state s h.live
  change out.rip = _ at pc
  refine ⟨events, run, ⟨pc.trans (congrArg (· + 41#64) h.pc), stack, live, direction, mem,
    hdr, key, pkt, msg, ?_, ?_⟩, path.trace⟩
  · have atSize : (pushSaves s).readSize .q (s.regs.rdi + 544#64) =
        s.mem.readSize .q (s.regs.rdi + 544#64) := by
      apply span_read64 (r := headerBuffer s) (off := 544)
        (show 552 ≤ 1064 from by decide) h.headerAccess.valid
      intro p inside
      rw [← mem]
      exact run.keeps_unwritable p (h.header_readonly inside)
    have stored := h.aadEncoding.count
    change (byteView s.mem).read64 (s.regs.rdi + 528#64 + 16#64) =
      BitVec.ofNat 64 (associatedList header).bytes.size at stored
    rw [← byteView_read64, BitVec.add_assoc, show 528#64 + 16#64 = 544#64 from rfl] at stored
    have fit : header.associated.size < 2 ^ 64 := by
      obtain ⟨clear, iv, decoded⟩ := h.matching
      have max := decoded.associated_bounds.2.1
      omega
    rw [aad]
    change ((pushSaves s).readSize .q (s.regs.rdi + 544#64)).toNat = _
    rw [atSize, stored]
    change (BitVec.ofNat 64 header.associated.size).toNat = _
    exact Nat.mod_eq_of_lt fit
  · have fitHeader : 24 ≤ packet.size := Nat.le_trans h.packetLayout.1 h.packetLayout.2.2.1
    have atSize : (pushSaves s).readSize .q (s.regs.rdx + 16#64) =
        s.mem.readSize .q (s.regs.rdx + 16#64) := by
      apply span_read64 (r := packetBuffer s packet) (off := 16) fitHeader h.packetAccess.valid
      intro p inside
      rw [← mem]
      exact run.keeps_unwritable p (h.packet_readonly inside)
    have stored := h.packetEncoding.count
    rw [← byteView_read64] at stored
    have fit : packet.bytes.size < 2 ^ 64 := by
      obtain ⟨clear, iv, decoded⟩ := h.matching
      have max := decoded.packetMax
      omega
    rw [count]
    change ((pushSaves s).readSize .q (s.regs.rdx + 16#64)).toNat = _
    rw [atSize, stored, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

structure GuardRegisters (s t : Cpu) : Prop where
  subtraction : t.regs.get .r15 = s.regs.get .r15 - s.regs.get .r14
  preserved : ∀ r : GPR, r ≠ .r15 → t.regs.get r = s.regs.get r
  live : t.ms = s.ms
  memory : t.mem = s.mem
  direction : t.flags.df = s.flags.df

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem guard_registers (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 97#64) = true) : GuardRegisters s (executeGuard s) := by
  dsimp only [executeGuard]
  rw [subtract_state _ live]
  let sub := {s with regs := s.regs.set .r15 (s.regs.get .r15 - s.regs.get .r14)
                     flags := Flags.sub .q (s.regs.get .r15) (s.regs.get .r14) s.flags
                     rip := s.rip + 3#64}
  have registers : ∀ t : Cpu, t.regs = sub.regs → t.ms = s.ms → t.mem = s.mem →
      t.flags.df = s.flags.df → GuardRegisters s t := by
    intro t regs status memory df
    refine ⟨?_, ?_, status, memory, df⟩
    · rw [regs]
      change (s.regs.set .r15 _).get .r15 = _
      rw [Regs.get_set_same]
    · intro r differs
      rw [regs]
      change (s.regs.set .r15 _).get r = _
      exact Regs.get_set_ne _ _ _ _ (Ne.symm differs)
  change GuardRegisters s (if Cc.b.eval sub.flags then step borrowBranch sub else _)
  have first : canonical (sub.rip + 2#64 + 92#64) = true := by simpa [sub, BitVec.add_assoc] using target
  unfold borrowBranch
  rw [conditional_state sub live .b 92 first]
  by_cases low : Cc.b.eval sub.flags = true
  · simp only [if_pos low]
    exact registers _ rfl rfl rfl rfl
  rw [if_neg low, if_neg low]
  let fell := {sub with rip := sub.rip + 2#64}
  change GuardRegisters s (if Cc.b.eval (step compareMinimum fell).flags then _ else _)
  have lowCmp := cmp_guard_state fell live 17 4
  unfold compareMinimum
  rw [lowCmp]
  let cmp := {fell with flags := Flags.sub .q (fell.regs.get .r15) 17 fell.flags
                        rip := fell.rip + 4#64}
  have second : canonical (cmp.rip + 2#64 + 86#64) = true := by
    simpa [cmp, fell, sub, BitVec.add_assoc] using target
  change GuardRegisters s (if Cc.b.eval cmp.flags then step shortBranch cmp else _)
  unfold shortBranch
  rw [conditional_state cmp live .b 86 second]
  by_cases short : Cc.b.eval cmp.flags = true
  · simp only [if_pos short]
    exact registers _ rfl rfl rfl rfl
  rw [if_neg short, if_neg short]
  let next := {cmp with rip := cmp.rip + 2#64}
  change GuardRegisters s (step longBranch (step compareMaximum next))
  have hiCmp := cmp_guard_state next live 1304 7
  unfold compareMaximum
  rw [hiCmp]
  let hi := {next with flags := Flags.sub .q (next.regs.get .r15) 1304 next.flags
                       rip := next.rip + 7#64}
  have third : canonical (hi.rip + 2#64 + 77#64) = true := by
    simpa [hi, next, cmp, fell, sub, BitVec.add_assoc] using target
  change GuardRegisters s (step longBranch hi)
  unfold longBranch
  rw [conditional_state hi live .a 77 third]
  exact registers _ rfl rfl rfl rfl

structure AfterGuard (initial staged : Cpu) (base : Val) (packet : ByteList) (header : Header) : Prop where
  pc : staged.rip = if (sealed packet.bytes header).size < 17 then base + 138#64 else base + 61#64
  stack : staged.regs.get .rsp = privateStack initial
  live : staged.ms = none
  direction : staged.flags.df = false
  mem : staged.mem = pushSaves initial
  headerArg : staged.regs.get .rbx = initial.regs.rdi
  keyArg : staged.regs.get .rbp = initial.regs.rsi
  packetArg : staged.regs.get .r12 = initial.regs.rdx
  messageArg : staged.regs.get .r13 = initial.regs.rcx
  headerCount : (staged.regs.get .r14).toNat = header.associated.size
  sealedCount : (staged.regs.get .r15).toNat = (sealed packet.bytes header).size

theorem replay_prefix {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s : Cpu}
    {packet header key capacity} (h : Entry base copy gcm wc wg a s packet header key capacity) :
    let guarded := executeGuard (executeLinear prologue s)
    ∃ events, LinkedReplay (wrapperFamily base wc wg) a s events guarded ∧
      AfterGuard s guarded base packet header ∧
      events = linearTrace prologue s ++ linearTrace (guardInstructions (executeLinear prologue s))
        (executeLinear prologue s) ∧
      AfterPrologue s (executeLinear prologue s) base packet header := by
  let pro := executeLinear prologue s
  obtain ⟨initialEvents, beginPath, fields, exactPrefix⟩ := replay_prologue h
  have loaded := beginPath.keeps_code h.codeRights (wrapper_loaded h.nativeLoaded)
  obtain ⟨guardEvents, steps⟩ := guard_path h.codeRights fields.pc fields.live
  have branchTarget : canonical (pro.rip + 97#64) = true := by
    rw [fields.pc, BitVec.add_assoc]
    exact (h.codeRights.code 138 (by rw [chunks_length]; decide)).1
  obtain ⟨maskingKey, iv, compatible⟩ := h.matching
  have bounds := guard_uses_decoded_sealed_count compatible pro fields.live branchTarget fields.packetCount fields.headerCount
  have got := guard_registers pro fields.live branchTarget
  have endPC : (executeGuard pro).rip =
      (if (sealed packet.bytes header).size < 17 then base + 138#64 else base + 61#64) := by
    rw [bounds.2.2, fields.pc]
    simp [BitVec.add_assoc]
  refine ⟨_, beginPath.append (steps.replay h.codeRights loaded), ⟨endPC, ?_, got.live.trans fields.live,
    got.direction.trans (fields.direction.trans h.direction), got.memory.trans fields.mem,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, congrArg₂ (· ++ ·) exactPrefix steps.trace, fields⟩
  · exact (got.preserved .rsp (by decide)).trans fields.stack
  · exact (got.preserved .rbx (by decide)).trans fields.headerArg
  · exact (got.preserved .rbp (by decide)).trans fields.keyArg
  · exact (got.preserved .r12 (by decide)).trans fields.packetArg
  · exact (got.preserved .r13 (by decide)).trans fields.messageArg
  · rw [got.preserved .r14 (by decide), fields.headerCount]
  · rw [got.subtraction, bounds.1]

end Discv5.MessageDecrypt.X86_64
