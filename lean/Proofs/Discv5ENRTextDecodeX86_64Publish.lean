import Proofs.Discv5ENRTextDecodeX86_64Scalar

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

def writtenLength (s : Cpu) : Address := s.regs.r13-(s.regs.rbp+24#64)
def offsetWritten (s : Cpu) : Mem := s.mem.writeN (s.regs.rbp+8#64) 24 8
def publishMemory (s : Cpu) : Mem := (offsetWritten s).writeN (s.regs.rbp+16#64) (writtenLength s) 8

def publishTrace (base : Address) (u : Cpu) : List Access :=
  [writing base 293 8 (u.regs.rbp+8#64) 8 24,plain base 301 4,plain base 305 3,
    writing base 308 4 (u.regs.rbp+16#64) 8 (writtenLength u),plain base 312 2]

set_option maxHeartbeats 2000000 in
theorem publish_result {s u : Cpu} (start : Cursor s.rip 84 u)
    (offsetImage : ImageLoaded s.rip (offsetWritten u)) (lengthImage : ImageLoaded s.rip (publishMemory u)) :
    ∃ t, Retires s.rip u (publishTrace s.rip u) t ∧ Cursor s.rip 89 t ∧
      t.mem = publishMemory u ∧ t.regs.rax = 0#64 ∧ t.regs.rsp = u.regs.rsp := by
  let a := {(advance u (sitePC s.rip 85)) with mem := offsetWritten u}
  have pc84 : u.rip+8#64 = sitePC s.rip 85 := rip_advance start rfl
  have addressOffset : Ea.addr {base := some .rbp,disp := 8} u (sitePC s.rip 85) = u.regs.rbp+8#64 := by
    simp [Ea.addr,Ea.offset,Regs.get]
  obtain ⟨ra,ca⟩ := storeWordImm start 24 _ 8 _ rfl rfl pc84 addressOffset offsetImage
  let b := update a .rax (u.regs.rbp+24#64) (sitePC s.rip 86)
  have pc85 : a.rip+4#64 = sitePC s.rip 86 := rip_advance ca rfl
  have addressBase : Ea.offset {base := some .rbp,disp := 24} a (sitePC s.rip 86) = u.regs.rbp+24#64 := by
    simp [Ea.offset,Regs.get,a,advance]
  obtain ⟨rb,cb⟩ := lea ca .q .rax _ 4 _ rfl rfl pc85 addressBase rfl
  let c := updateFlags b .r13 (writtenLength u) (Flags.sub .q b.regs.r13 b.regs.rax b.flags) (sitePC s.rip 87)
  have pc86 : b.rip+3#64 = sitePC s.rip 87 := rip_advance cb rfl
  obtain ⟨rc,cc⟩ := subReg cb .r13 .rax 3 rfl pc86 rfl
  let d := {(advance c (sitePC s.rip 88)) with mem := publishMemory u}
  have pc87 : c.rip+4#64 = sitePC s.rip 88 := rip_advance cc rfl
  have addressCount : Ea.addr {base := some .rbp,disp := 16} c (sitePC s.rip 88) = u.regs.rbp+16#64 := by
    simp [Ea.addr,Ea.offset,Regs.get,c,b,a,updateFlags,update,advance,Regs.set]
  obtain ⟨rd,cd⟩ := storeWord cc .r13 _ 4 _ rfl rfl pc87 addressCount lengthImage
  have pc88 : d.rip+2#64 = sitePC s.rip 89 := rip_advance cd rfl
  obtain ⟨re,ce⟩ := zeroReg cd .rax 2 rfl pc88 rfl
  exact ⟨logicUpdate d .d .rax 0 (sitePC s.rip 89),ra.trans (rb.trans (rc.trans (rd.trans re))),
    ce,rfl,rfl,rfl⟩

end Discv5.ENRTextDecode.X86_64
