import Proofs.Discv5ShellSendX86_64LinuxDatagram

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def syscallSetup (s v : Cpu) (n : Nat) : Cpu :=
  let u := routeDestination v
  {u with
    regs := {u.regs with
      r9 := if 0 < n then v.regs.rax else u.regs.r9
      rdi := if 1 < n then s.mem.readSize .q s.regs.rdi else u.regs.rdi
      rsi := if 2 < n then s.regs.rsi + 56 else u.regs.rsi
      rdx := if 3 < n then s.mem.readSize .q (s.regs.rsi + 48) else u.regs.rdx
      r10 := if 4 < n then 0 else u.regs.r10
      r8 := if 5 < n then sockaddrAddress s else u.regs.r8
      rax := if 6 < n then 44 else u.regs.rax}
    flags := if 4 < n then Flags.logic .d 0 (u.oracle.bits u.oracle.cursor) u.flags else u.flags
    oracle := if 4 < n then {u.oracle with cursor := u.oracle.cursor + 1} else u.oracle
    rip := s.rip + BitVec.ofNat 64 linuxOffsets[23+n]!}

theorem first_setup {s v : Cpu} (pc : v.rip = s.rip + 81) (length : v.regs.rax ≠ 0#64) :
    syscallSetup s v 0 = routeDestination v := by
  simp [syscallSetup, routeDestination, testDestination, setFamilyError, pc, length, Cpu.setRip,
    BitVec.add_assoc, linuxOffsets]

theorem syscall_setup_step {g : Grants} {table socket endpoint payload s v}
    (e : Entry g table socket (.send endpoint payload) s) (c : SendCompletion) (prep : Prepared s v)
    (n : Nat) (fit : n < 7) :
    ∃ trace, Replay c s.rip (continuation s) (syscallSetup s v n)
      trace [] (syscallSetup s v (n+1)) ∧ trace.length = 1 ∧ trace = syscallSetupTrace s n := by
  have live (k : Nat) : (syscallSetup s v k).ms = none := prep.live
  have stable (k : Nat) : Frame s (syscallSetup s v k) := prep.frame
  have ac (k : Nat) : (syscallSetup s v k).regs.get .rbp = s.regs.rsi := prep.action
  have ctx (k : Nat) : (syscallSetup s v k).regs.get .rbx = s.regs.rdi := prep.context
  have stack (k : Nat) : (syscallSetup s v k).regs.get .rsp = sockaddrAddress s := prep.stack
  have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : step ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩ (syscallSetup s v 0) =
        syscallSetup s v 1 := by
      rw [step_mov_reg_reg .q .r9 .rax (live 0)]
      simp [syscallSetup, routeDestination, testDestination, setFamilyError, Cpu.setRip,
        Regs.set, Regs.get, Cpu.getReg, Value.writeView_q, Value.trunc_q, linuxOffsets, BitVec.add_assoc]
    exact ⟨_, userStep e c ⟨23, by decide⟩ _ rfl (live 0) (stable 0) rfl eq, rfl, rfl⟩
  · let addr : Ea := {base := some .rbx}
    have readAddr : addr.addr (syscallSetup s v 1) ((syscallSetup s v 1).rip + 3#64) = s.regs.rdi := by
      simp [addr, Ea.addr, Ea.offset, ctx]
    have word := context_word e (stable 1) 0 (by decide)
    have eq : step ⟨.mov .q (.reg .rdi) (.mem addr), 3⟩ (syscallSetup s v 1) =
        syscallSetup s v 2 := by
      rw [step_mov_reg_mem .q .rdi addr (live 1) rfl, readAddr,
        show (syscallSetup s v 1).mem.readSize .q s.regs.rdi = s.mem.readSize .q s.regs.rdi by simpa using word,
        Value.writeView_q]
      simp [syscallSetup, Regs.set, linuxOffsets, BitVec.add_assoc]
    refine ⟨_, userStep e c ⟨24, by decide⟩ ⟨.mov .q (.reg .rdi) (.mem addr), 3⟩ rfl (live 1) (stable 1) rfl eq, rfl, ?_⟩
    simp only [observe, readAddr]
    rfl
  · let addr : Ea := {base := some .rbp, disp := 56}
    have pointer : addr.offset (syscallSetup s v 2) ((syscallSetup s v 2).rip + 4#64) = s.regs.rsi + 56#64 := by
      simp [addr, Ea.offset, ac]
    have eq : step ⟨.lea .q .rsi addr, 4⟩ (syscallSetup s v 2) = syscallSetup s v 3 := by
      rw [step_lea .q .rsi addr (live 2) rfl, pointer, Value.writeView_q]
      simp [syscallSetup, Regs.set, linuxOffsets, BitVec.add_assoc]
    exact ⟨_, userStep e c ⟨25, by decide⟩ _ rfl (live 2) (stable 2) rfl eq, rfl, rfl⟩
  · let addr : Ea := {base := some .rbp, disp := 48}
    have readAddr : addr.addr (syscallSetup s v 3) ((syscallSetup s v 3).rip + 4#64) = s.regs.rsi + 48#64 := by
      simp [addr, Ea.addr, Ea.offset, ac]
    have word := action_word e (stable 3) 48 (by simp [actionRegion])
    have eq : step ⟨.mov .q (.reg .rdx) (.mem addr), 4⟩ (syscallSetup s v 3) =
        syscallSetup s v 4 := by
      rw [step_mov_reg_mem .q .rdx addr (live 3) rfl, readAddr, word, Value.writeView_q]
      simp [syscallSetup, Regs.set, linuxOffsets, BitVec.add_assoc]
    refine ⟨_, userStep e c ⟨26, by decide⟩ ⟨.mov .q (.reg .rdx) (.mem addr), 4⟩ rfl (live 3) (stable 3) rfl eq, rfl, ?_⟩
    simp only [observe, readAddr]
    rfl
  · have eq : step ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩ (syscallSetup s v 4) =
        syscallSetup s v 5 := by
      rw [step_xor_reg_reg .d .r10 .r10 (live 4)]
      simp [syscallSetup, Regs.set, Value.writeView, Value.trunc, Size.mask, linuxOffsets, BitVec.add_assoc]
    exact ⟨_, userStep e c ⟨27, by decide⟩ _ rfl (live 4) (stable 4) rfl eq, rfl, rfl⟩
  · have eq : step ⟨.mov .q (.reg .r8) (.reg .rsp), 3⟩ (syscallSetup s v 5) =
        syscallSetup s v 6 := by
      rw [step_mov_reg_reg .q .r8 .rsp (live 5), Cpu.getReg, Value.trunc_q, stack, Value.writeView_q]
      simp [syscallSetup, Regs.set, linuxOffsets, BitVec.add_assoc]
    exact ⟨_, userStep e c ⟨28, by decide⟩ _ rfl (live 5) (stable 5) rfl eq, rfl, rfl⟩
  · have eq : step ⟨.mov .d (.reg .rax) (.imm 44), 5⟩ (syscallSetup s v 6) =
        syscallSetup s v 7 := by
      rw [step_mov_reg_imm .d .rax 44 (live 6)]
      simp [syscallSetup, Regs.set, Value.writeView, Value.trunc, Size.mask, linuxOffsets, BitVec.add_assoc]
    exact ⟨_, userStep e c ⟨29, by decide⟩ _ rfl (live 6) (stable 6) rfl eq, rfl, rfl⟩

theorem syscall_setup {g : Grants} {table socket endpoint payload s v}
    (e : Entry g table socket (.send endpoint payload) s) (c : SendCompletion) (prep : Prepared s v)
    (pc : v.rip = s.rip + 81) (length : v.regs.rax ≠ 0#64) :
    ∀ n ≤ 7, ∃ trace, Replay c s.rip (continuation s) (routeDestination v)
      trace [] (syscallSetup s v n) ∧ trace.length = n ∧
        trace = (List.range n).flatMap (syscallSetupTrace s) := by
  intro n fit
  induction n with
  | zero =>
    exact ⟨[], first_setup pc length ▸ .done _, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨xs, before, measure, xsEq⟩ := ih (by omega)
    obtain ⟨ys, step, one, ysEq⟩ := syscall_setup_step e c prep n (by omega)
    exact ⟨xs ++ ys, before.append step, by simp [measure, one], by simp [List.range_succ, xsEq, ysEq]⟩

theorem syscall_step {g : Grants} {table socket endpoint payload s v}
    (e : Entry g table socket (.send endpoint payload) s) (c : SendCompletion) (prep : Prepared s v) :
    Replay c s.rip (continuation s) (syscallSetup s v 7)
      [.send (syscallSetup s v 7).rip (arguments (syscallSetup s v 7))]
      [transferred c (syscallSetup s v 7)] (completeSend c (syscallSetup s v 7)) := by
  have bytes : fetch (syscallSetup s v 7) 2 = bytesAt trapSite :=
    live_fetch e (s := syscallSetup s v 7) prep.frame trapSite rfl
  refine .syscall prep.live (still_running e trapSite rfl) rfl bytes ?_ (.done _)
  rw [bytes]
  rfl

theorem send_arguments {g : Grants} {table socket endpoint payload s v}
    (e : Entry g table socket (.send endpoint payload) s)
    (result : v.regs.rax = BitVec.ofNat 64 (datagramLayout socket endpoint).length) :
    arguments (syscallSetup s v 7) =
      ⟨44, socket.descriptor.toBitVec, s.regs.rsi + 56, BitVec.ofNat 64 payload.length, 0,
        sockaddrAddress s, BitVec.ofNat 64 (datagramLayout socket endpoint).length⟩ := by
  have socketFd := e.socketEncoding.1
  have count : s.mem.readSize .q (s.regs.rsi + 48#64) = BitVec.ofNat 64 payload.length := e.actionEncoding.2.2.1
  simp [arguments, syscallSetup, result, socketFd, count]

theorem send_transfer {g : Grants} {table socket endpoint payload s v}
    (e : Entry g table socket (.send endpoint payload) s) (c : SendCompletion) (prep : Prepared s v)
    (result : v.regs.rax = BitVec.ofNat 64 (datagramLayout socket endpoint).length)
    (written : ∀ i < 32, v.mem.read (sockaddrAddress s + BitVec.ofNat 64 i) =
      ((datagramLayout socket endpoint).byte i).toBitVec) :
    transferred c (syscallSetup s v 7) =
      ⟨⟨44, socket.descriptor.toBitVec, s.regs.rsi + 56, BitVec.ofNat 64 payload.length, 0, sockaddrAddress s,
        BitVec.ofNat 64 (datagramLayout socket endpoint).length⟩,
        payload, (List.range (datagramLayout socket endpoint).length).map (datagramLayout socket endpoint).byte, c.reply⟩ := by
  have count : s.mem.readSize .q (s.regs.rsi + 48#64) = BitVec.ofNat 64 payload.length := e.actionEncoding.2.2.1
  have bound := e.checkedAction.2
  have lenBound := sockaddr_length_cases socket endpoint
  have payloadNat : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have destNat : (BitVec.ofNat 64 (datagramLayout socket endpoint).length).toNat =
      (datagramLayout socket endpoint).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have source := payload_bytes e prep
  have dest := destination_bytes (s := s) written
  unfold transferred
  rw [send_arguments e result]
  have p : (syscallSetup s v 7).regs.rsi = s.regs.rsi + 56 := rfl
  have n : (syscallSetup s v 7).regs.rdx = BitVec.ofNat 64 payload.length := count
  have da : (syscallSetup s v 7).regs.r8 = sockaddrAddress s := rfl
  have dn : (syscallSetup s v 7).regs.r9 = BitVec.ofNat 64 (datagramLayout socket endpoint).length := result
  have m : (syscallSetup s v 7).mem = v.mem := rfl
  rw [p, n, da, dn, m, payloadNat, destNat, source, dest]

end Discv5.ShellSend.X86_64.Linux
