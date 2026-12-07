import Proofs.Discv5SendPacketX86_64Reserve

namespace Discv5.SendPacket.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spill_one_less)

set_option maxRecDepth 6500
set_option maxHeartbeats 3200000

theorem lea_site {g : Grants} {actual : Nat} {s u : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s u.mem) (i j : Site) (live : u.ms = none)
    (here : u.rip = sitePC s.rip i) (dst : GPR) (src : Ea) (n : Nat)
    (op : instructions[i]! = ⟨.lea .q dst src, n⟩) (edge : offsets[i]! + n = offsets[j]!)
    (valid : src.lock = false) :
    Replay s.rip (continuation s) u [plain s i]
      (registerAt u dst (src.offset u (sitePC s.rip j)) (sitePC s.rip j)) := by
  apply run_site entry frame i live here
  · rw [op, step_lea .q dst src live valid, here, adjacent _ i j n edge]
    rfl
  · simp [plain, observe, Discv5.Action.X86_64.observe, here, op]

def copyCall (s u : Cpu) (resume : Address) : Cpu :=
  {u with regs := u.regs.set .rsp (spillAddress s 8)
          mem := u.mem.writeSize .q (spillAddress s 8) resume
          rip := copyPC s.rip}

theorem copy_site {g : Grants} {actual : Nat} {s u : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s u.mem) (i j : Site) (live : u.ms = none)
    (here : u.rip = sitePC s.rip i) (st : u.regs.rsp = spillAddress s 7)
    (displacement : Address) (op : instructions[i]! = ⟨.call (.rel displacement), 5⟩)
    (edge : offsets[i]! + 5 = offsets[j]!) (dest : sitePC s.rip i + 5#64 + displacement = copyPC s.rip) :
    Replay s.rip (continuation s) u [writeAccess s i (spillAddress s 8)] (copyCall s u (sitePC s.rip j)) := by
  have canonicalTarget : canonical (copyPC s.rip) = true := by
    have inside := offset_in (entry.codeValid (copyCode s) (by simp [imageRegions])) (by decide : 0 < 9)
    change (copyCode s).Contains ((copyCode s).base + 0#64) at inside
    rw [BitVec.add_zero] at inside
    exact (entry.codeGrant (copyCode s) (by simp [imageRegions]) _ inside).2
  have target : u.rip + 5#64 + displacement = copyPC s.rip := here ▸ dest
  have next : u.rip + 5#64 = sitePC s.rip j := here ▸ adjacent _ i j 5 edge
  apply run_site entry frame i live here
  · rw [op, step_call_rel displacement live (target.symm ▸ canonicalTarget)]
    change {u with mem := u.mem.writeSize .q (u.regs.rsp - 8#64) (u.rip + 5#64)
                   regs := u.regs.set .rsp (u.regs.rsp - 8#64)
                   rip := u.rip + 5#64 + displacement} = _
    rw [target, next, st, spill_one_less]
    rfl
  · rw [op]
    change (⟨u.rip, 5, none, some (u.regs.rsp - 8#64, 8)⟩ : Access) = _
    rw [here, st, spill_one_less]
    simp [writeAccess, plain, op]

def endpointArgs (s v : Cpu) : Cpu :=
  let a := registerAt (acceptedState s v) .r13 v.regs.rax (sitePC s.rip 18)
  let b := registerAt a .rdi (v.regs.rax + 16#64) (sitePC s.rip 19)
  let c := registerAt b .rsi v.regs.rbx (sitePC s.rip 20)
  registerAt c .rdx 32 (sitePC s.rip 21)

def endpointEntryState (s v : Cpu) : Cpu := copyCall s (endpointArgs s v) (endpointResume s.rip)

def endpointTrace (s : Cpu) : List Access :=
  [plain s 15, plain s 16, plain s 17, plain s 18, plain s 19, plain s 20,
    writeAccess s 21 (spillAddress s 8)]

theorem endpoint_path {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (live : v.ms = none) (pc : v.rip = actionResume s.rip)
    (st : v.regs.rsp = spillAddress s 7) (nonzero : v.regs.rax ≠ 0#64) :
    Replay s.rip (continuation s) v (endpointTrace s) (endpointEntryState s v) := by
  let a := registerAt (acceptedState s v) .r13 v.regs.rax (sitePC s.rip 18)
  let b := registerAt a .rdi (v.regs.rax + 16#64) (sitePC s.rip 19)
  let c := registerAt b .rsi v.regs.rbx (sitePC s.rip 20)
  have h15 := test_output entry frame live pc
  have h16 := branch_result entry frame live false (beq_eq_false_iff_ne.mpr nonzero)
  have h17 : Replay s.rip (continuation s) (acceptedState s v) [plain s 17] a :=
    register_move (u := (acceptedState s v)) entry frame 17 18 live rfl .r13 .rax 3 rfl rfl
  have h18 : Replay s.rip (continuation s) a [plain s 18] b :=
    by simpa [Ea.offset, Regs.get, Regs.set, a, b, registerAt] using
      (lea_site (u := a) entry frame 18 19 live rfl .rdi {base := some .r13, disp := 16} 4 rfl rfl rfl)
  have h19 : Replay s.rip (continuation s) b [plain s 19] c :=
    register_move (u := b) entry frame 19 20 live rfl .rsi .rbx 3 rfl rfl
  have h20 : Replay s.rip (continuation s) c [plain s 20] (endpointArgs s v) :=
    immediate_move (u := c) entry frame 20 21 live rfl .rdx 32 5 rfl rfl rfl
  have h21 : Replay s.rip (continuation s) (endpointArgs s v) [writeAccess s 21 (spillAddress s 8)]
      (endpointEntryState s v) :=
    copy_site (u := (endpointArgs s v)) entry frame 21 22 live rfl st (-6667#64) rfl rfl (endpoint_copy_target s.rip)
  exact h15.append (h16.append (h17.append (h18.append (h19.append (h20.append h21)))))

def lengthStored (s v : Cpu) : Cpu :=
  {v with mem := v.mem.writeSize .q (v.regs.r13 + 48#64) v.regs.r12
          rip := sitePC s.rip 23}

def packetArgs (s v : Cpu) : Cpu :=
  let a := registerAt (lengthStored s v) .rdi (v.regs.r13 + 56#64) (sitePC s.rip 24)
  let b := registerAt a .rsi (v.regs.rbp + 24#64) (sitePC s.rip 25)
  registerAt b .rdx v.regs.r12 (sitePC s.rip 26)

def packetEntryState (s v : Cpu) : Cpu := copyCall s (packetArgs s v) (packetResume s.rip)

def packetTrace (s : Cpu) (out : Address) : List Access :=
  [writeAccess s 22 (out + 48#64), plain s 23, plain s 24, plain s 25,
    writeAccess s 26 (spillAddress s 8)]

theorem length_store_path {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (live : v.ms = none) (pc : v.rip = endpointResume s.rip) :
    Replay s.rip (continuation s) v [writeAccess s 22 (v.regs.r13 + 48#64)] (lengthStored s v) := by
  let target : Ea := {base := some .r13, disp := 48}
  apply run_site entry frame 22 live pc
  · change step ⟨.mov .q (.mem target) (.reg .r12), 4⟩ v = _
    rw [step_mov_mem_reg (s := v) (len := 4) .q target .r12 live rfl, pc]
    have targetAddr : target.addr v (endpointResume s.rip + 4#64) = v.regs.r13 + 48#64 := by
      simp [target, Ea.addr, Ea.offset, Regs.get]
    rw [targetAddr]
    change {v with mem := v.mem.writeSize .q (v.regs.r13 + 48#64) (v.getReg .q .r12),
                    rip := sitePC s.rip 22 + 4#64} = _
    rw [adjacent _ 22 23 4 rfl]
    simp [lengthStored, Cpu.getReg, Regs.get, Value.trunc_q]
  · change (⟨v.rip, 4, none, some (target.addr v (v.rip + 4#64), 8)⟩ : Access) = _
    simp [pc, endpointResume, writeAccess, plain, target, Ea.addr, Ea.offset, Regs.get]
    rfl

theorem packet_path {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (written : AuthorityFrame s (lengthStored s v).mem)
    (live : v.ms = none) (pc : v.rip = endpointResume s.rip)
    (st : v.regs.rsp = spillAddress s 7) :
    Replay s.rip (continuation s) v (packetTrace s v.regs.r13) (packetEntryState s v) := by
  let a := registerAt (lengthStored s v) .rdi (v.regs.r13 + 56#64) (sitePC s.rip 24)
  let b := registerAt a .rsi (v.regs.rbp + 24#64) (sitePC s.rip 25)
  have h22 := length_store_path entry frame live pc
  have h23 : Replay s.rip (continuation s) (lengthStored s v) [plain s 23] a :=
    by simpa [Ea.offset, Regs.get, a, lengthStored] using
      (lea_site (u := lengthStored s v) entry written 23 24 live rfl .rdi {base := some .r13, disp := 56} 4 rfl rfl rfl)
  have h24 : Replay s.rip (continuation s) a [plain s 24] b :=
    by simpa [Ea.offset, Regs.get, Regs.set, a, b, registerAt, lengthStored] using
      (lea_site (u := a) entry written 24 25 live rfl .rsi {base := some .rbp, disp := 24} 4 rfl rfl rfl)
  have h25 : Replay s.rip (continuation s) b [plain s 25] (packetArgs s v) :=
    register_move (u := b) entry written 25 26 live rfl .rdx .r12 3 rfl rfl
  have h26 : Replay s.rip (continuation s) (packetArgs s v) [writeAccess s 26 (spillAddress s 8)]
      (packetEntryState s v) :=
    copy_site (u := (packetArgs s v)) entry written 26 27 live rfl st (-6687#64) rfl rfl (packet_copy_target s.rip)
  exact h22.append (h23.append (h24.append (h25.append h26)))

end Discv5.SendPacket.X86_64
