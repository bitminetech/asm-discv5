import Proofs.Discv5SetEndpointX86_64Dispatch

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6000

theorem imm_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (dst : GPR) (value : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .d (.reg dst) (.imm value),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]!+BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay g initial.rip (continuation initial) s [marked initial.rip i]
      (movePC s dst (Value.trunc .d value) (sitePC initial.rip j)) := by
  apply retire_at entry cursor
  · rw [op,step_mov_reg_imm .d dst value cursor.live,cursor.pc,site_add _ i j _ edge]
    simp [movePC,Value.writeView,Value.trunc,Size.mask,BitVec.and_assoc]
  · rw [op]
    exact congrArg (fun pc => (⟨pc,len,none,none⟩ : Access)) cursor.pc

theorem lea_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (dst : GPR) (ea : Ea) (len : Nat) (value : Address)
    (op : instructionAt i = ⟨.lea .q dst ea,len⟩) (unlocked : ea.lock = false)
    (effective : ea.offset s (s.rip+BitVec.ofNat 64 len) = value)
    (edge : BitVec.ofNat 64 offsets[i.val]!+BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay g initial.rip (continuation initial) s [marked initial.rip i]
      (movePC s dst value (sitePC initial.rip j)) := by
  apply retire_at entry cursor
  · rw [op, step_lea .q dst ea cursor.live unlocked, effective, cursor.pc, site_add _ i j _ edge]
    simp [movePC,Value.writeView_q]
  · rw [op]
    exact congrArg (fun pc => (⟨pc,len,none,none⟩ : Access)) cursor.pc

def ip4Setup (initial s : Cpu) : Cpu :=
  let a := movePC s .rdi s.regs.rbx (sitePC initial.rip 14)
  let b := movePC a .rsi (initial.rip - 3724#64) (sitePC initial.rip 15)
  let c := movePC b .rdx 2 (sitePC initial.rip 16)
  let d := movePC c .rcx (s.regs.rbp + 16#64) (sitePC initial.rip 17)
  movePC d .r8 4 (sitePC initial.rip 18)

theorem ip4_setup {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 13 s) :
    Replay g initial.rip (continuation initial) s ([13,14,15,16,17].map (marked initial.rip))
      (ip4Setup initial s) ∧ Cursor initial.rip 18 (ip4Setup initial s) := by
  let a := movePC s .rdi s.regs.rbx (sitePC initial.rip 14)
  let b := movePC a .rsi (initial.rip - 3724#64) (sitePC initial.rip 15)
  let c := movePC b .rdx 2 (sitePC initial.rip 16)
  let d := movePC c .rcx (s.regs.rbp + 16#64) (sitePC initial.rip 17)
  have ca : Cursor initial.rip 14 a := ⟨cursor.loaded,cursor.live,rfl⟩
  have cb : Cursor initial.rip 15 b := ⟨cursor.loaded,cursor.live,rfl⟩
  have cc : Cursor initial.rip 16 c := ⟨cursor.loaded,cursor.live,rfl⟩
  have cd : Cursor initial.rip 17 d := ⟨cursor.loaded,cursor.live,rfl⟩
  let key : Ea := {ripRel := true, disp := -3767}
  let addr : Ea := {base := some .rbp, disp := 16}
  have keyAddress : key.offset a (a.rip+7#64) = initial.rip-3724#64 := by
    simpa [key,Ea.offset,a,movePC] using (literal_targets initial.rip).1
  have valueAddress : addr.offset c (c.rip+4#64) = s.regs.rbp+16#64 := by
    simp [addr,Ea.offset,c,b,a,movePC,Regs.get,Regs.set]
  have first := move_at (j:=14) entry cursor .rdi .rbx 3 rfl (by decide)
  have second := lea_at (j:=15) entry ca .rsi key 7 (initial.rip-3724#64) rfl rfl keyAddress (by decide)
  have third := imm_at (j:=16) entry cb .rdx 2 5 rfl (by decide)
  have fourth := lea_at (j:=17) entry cc .rcx addr 4 (s.regs.rbp+16#64) rfl rfl valueAddress (by decide)
  have fifth := imm_at (j:=18) entry cd .r8 4 6 rfl (by decide)
  constructor
  · simpa [ip4Setup,a,b,c,d,Value.trunc,Size.mask] using
      first.append (second.append (third.append (fourth.append fifth)))
  · exact ⟨cursor.loaded,cursor.live,rfl⟩

def ip6Setup (initial s : Cpu) : Cpu :=
  let a := movePC s .rdi s.regs.rbx (sitePC initial.rip 26)
  let b := movePC a .rsi (initial.rip - 3716#64) (sitePC initial.rip 27)
  let c := movePC b .rdx 3 (sitePC initial.rip 28)
  let d := movePC c .rcx (s.regs.rbp + 16#64) (sitePC initial.rip 29)
  movePC d .r8 16 (sitePC initial.rip 30)

theorem ip6_setup {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 25 s) :
    Replay g initial.rip (continuation initial) s ([25,26,27,28,29].map (marked initial.rip))
      (ip6Setup initial s) ∧ Cursor initial.rip 30 (ip6Setup initial s) := by
  let a := movePC s .rdi s.regs.rbx (sitePC initial.rip 26)
  let b := movePC a .rsi (initial.rip - 3716#64) (sitePC initial.rip 27)
  let c := movePC b .rdx 3 (sitePC initial.rip 28)
  let d := movePC c .rcx (s.regs.rbp + 16#64) (sitePC initial.rip 29)
  have ca : Cursor initial.rip 26 a := ⟨cursor.loaded,cursor.live,rfl⟩
  have cb : Cursor initial.rip 27 b := ⟨cursor.loaded,cursor.live,rfl⟩
  have cc : Cursor initial.rip 28 c := ⟨cursor.loaded,cursor.live,rfl⟩
  have cd : Cursor initial.rip 29 d := ⟨cursor.loaded,cursor.live,rfl⟩
  let key : Ea := {ripRel := true, disp := -3813}
  let addr : Ea := {base := some .rbp, disp := 16}
  have keyAddress : key.offset a (a.rip+7#64) = initial.rip-3716#64 := by
    simpa [key,Ea.offset,a,movePC] using (literal_targets initial.rip).2.2.1
  have valueAddress : addr.offset c (c.rip+4#64) = s.regs.rbp+16#64 := by
    simp [addr,Ea.offset,c,b,a,movePC,Regs.get,Regs.set]
  have first := move_at (j:=26) entry cursor .rdi .rbx 3 rfl (by decide)
  have second := lea_at (j:=27) entry ca .rsi key 7 (initial.rip-3716#64) rfl rfl keyAddress (by decide)
  have third := imm_at (j:=28) entry cb .rdx 3 5 rfl (by decide)
  have fourth := lea_at (j:=29) entry cc .rcx addr 4 (s.regs.rbp+16#64) rfl rfl valueAddress (by decide)
  have fifth := imm_at (j:=30) entry cd .r8 16 6 rfl (by decide)
  constructor
  · simpa [ip6Setup,a,b,c,d,Value.trunc,Size.mask] using
      first.append (second.append (third.append (fourth.append fifth)))
  · exact ⟨cursor.loaded,cursor.live,rfl⟩

theorem ip4_registers (initial s : Cpu) :
    (ip4Setup initial s).regs.rdi = s.regs.rbx ∧
    (ip4Setup initial s).regs.rsi = initial.rip - 3724#64 ∧
    (ip4Setup initial s).regs.rdx = 2#64 ∧
    (ip4Setup initial s).regs.rcx = s.regs.rbp + 16#64 ∧
    (ip4Setup initial s).regs.r8 = 4#64 ∧
    (ip4Setup initial s).regs.rsp = s.regs.rsp := by
  simp [ip4Setup,movePC,Regs.set]

theorem ip6_registers (initial s : Cpu) :
    (ip6Setup initial s).regs.rdi = s.regs.rbx ∧
    (ip6Setup initial s).regs.rsi = initial.rip - 3716#64 ∧
    (ip6Setup initial s).regs.rdx = 3#64 ∧
    (ip6Setup initial s).regs.rcx = s.regs.rbp + 16#64 ∧
    (ip6Setup initial s).regs.r8 = 16#64 ∧
    (ip6Setup initial s).regs.rsp = s.regs.rsp := by
  simp [ip6Setup,movePC,Regs.set]

end Discv5.SetEndpoint.X86_64
