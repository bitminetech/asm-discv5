import Proofs.Discv5NodesRecordX86_64Fill

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

def handoffTrace (base item sp : Address) : List Access :=
  [⟨sitePC base 29,4,some (item+8#64,8),none⟩,event base 30,event base 31,event base 32,
   ⟨sitePC base 33,4,some (sp,8),none⟩,⟨sitePC base 34,5,none,some (sp-8#64,8)⟩]

def addressed (s : Cpu) (base addr width : Address) : Cpu :=
  {s with regs := {s.regs with rsi := addr-width}, flags := Flags.sub .q addr width s.flags, rip := sitePC base 32}

def handoff (s : Cpu) (base addr width record size : Address) :=
  let a := addressed s base addr width
  let b := movePC a .rdi (record+24#64) (sitePC base 33)
  let c := movePC b .rdx size (sitePC base 34)
  (c.push .q (sitePC base 35)).setRip (childPC base .copy)

theorem handoff_run {initial s : Cpu} (entry : SaveEntry initial) (start : Cursor initial 29 s)
    {item work record offset width size : Address}
    (arg : s.regs.rbx = item) (workspace : s.regs.r15 = work) (recBase : s.regs.r13 = record)
    (pre : s.regs.r14 = width)
    (data : s.mem.readSize .q (item+8#64) = offset) (len : s.mem.readSize .q s.regs.rsp = size)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s (handoffTrace initial.rip item s.regs.rsp)
      (handoff s initial.rip (work+offset+9408#64) width record size) := by
  let a := movePC s .rsi offset (sitePC initial.rip 30)
  let b := movePC a .rsi (work+offset+9408#64) (sitePC initial.rip 31)
  let c := addressed s initial.rip (work+offset+9408#64) width
  let d := movePC c .rdi (record+24#64) (sitePC initial.rip 33)
  have load := start.loadAt (j := 30) entry .rsi (relative .rbx 8) 4 rfl rfl rfl
  dsimp only at load
  have read : (relative .rbx 8).addr s (s.rip + BitVec.ofNat 64 4) = item+8#64 := by
    simp [relative,Ea.addr,Ea.offset,Regs.get,arg]
  rw [read,data] at load
  obtain ⟨r29,ca⟩ := load
  change Cursor initial 30 a at ca
  let ea : Ea := {base := some .r15, index := some .rsi, disp := 9408}
  have offsetEq : ea.offset a (a.rip + BitVec.ofNat 64 8) = work+offset+9408#64 := by
    simp [ea,Ea.offset,Scale.toVal,a,movePC,Regs.get,Regs.set,workspace]
  have sum : step (instructionAt 30) a = b := by
    change step ⟨.lea .q .rsi ea,8⟩ a = _
    rw [step_lea .q .rsi ea ca.live rfl,offsetEq,ca.pc,site_add _ 30 31 _ rfl]
    simp [b,movePC,Value.writeView_q]
  have r30 := ca.instruction entry sum (show observe a (instructionAt 30) = event initial.rip 30 from rfl)
  have cb : Cursor initial 31 b := ⟨rfl,ca.live,ca.image⟩
  have diff : step (instructionAt 31) b = c := by
    change step ⟨.bin .sub .q (.reg .rsi) (.reg .r14),3⟩ b = _
    rw [step_sub_reg_reg .q .rsi .r14 cb.live,cb.pc,site_add _ 31 32 3#64 rfl]
    simp [Cpu.getReg,Value.writeView_q,Flags.subResult,c,addressed,b,a,movePC,Regs.get,Regs.set,pre]
  have r31 := cb.instruction entry diff (show observe b (instructionAt 31) = event initial.rip 31 from rfl)
  have cc : Cursor initial 32 c := ⟨rfl,start.live,start.image⟩
  have dst := cc.leaAt (j := 33) entry .rdi .r13 24 4 rfl rfl
  dsimp only at dst
  rw [show c.regs.get .r13 = record from recBase] at dst
  obtain ⟨r32,cd⟩ := dst
  change Cursor initial 33 d at cd
  have saved := cd.loadAt (j := 34) entry .rdx (relative .rsp 0) 4 rfl rfl rfl
  dsimp only at saved
  have spill : (relative .rsp 0).addr d (d.rip + BitVec.ofNat 64 4) = s.regs.rsp := by
    simp [relative,Ea.addr,Ea.offset,Regs.get,d,c,addressed,movePC,Regs.set]
  rw [spill,show d.mem.readSize .q s.regs.rsp = size from len] at saved
  obtain ⟨r33,ce⟩ := saved
  have r34 := ce.call (j := 35) entry .copy (-14110) rfl rfl rfl valid
  have path := r29.append (r30.append (r31.append (r32.append (r33.append r34))))
  simp only [handoff,d,c,addressed,movePC,Regs.set] at path ⊢
  exact path

end Discv5.NodesRecord.X86_64
